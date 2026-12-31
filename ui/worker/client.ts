// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The interface side of the compute worker. `createComputeClient` returns a Web Worker client
// when the environment has Workers, and an inline client (same functions, same thread, run
// from a timer so that the interface can repaint first) otherwise, e.g. in tests.

import { compute } from './compute';
import type { ComputeRequest, ComputeResponse } from './protocol';

export interface ComputeClient {
  run(request: ComputeRequest): Promise<ComputeResponse>;
  /** Abandon the pending computations (the worker is restarted). */
  cancel(): void;
}

export class CancelledError extends Error {
  constructor() {
    super('cancelled');
    this.name = 'CancelledError';
  }
}

export function inlineClient(): ComputeClient {
  let epoch = 0;
  return {
    run: (request) => {
      const mine = epoch;
      return new Promise<ComputeResponse>((resolve, reject) => {
        setTimeout(() => {
          if (mine !== epoch) reject(new CancelledError());
          else resolve(compute(request));
        }, 0);
      });
    },
    cancel: () => {
      epoch++;
    },
  };
}

type Pending = {
  readonly resolve: (r: ComputeResponse) => void;
  readonly reject: (e: unknown) => void;
};

export function workerClient(): ComputeClient {
  let worker: Worker | undefined;
  let next = 1;
  const pending = new Map<number, Pending>();
  const start = (): Worker => {
    const w = new Worker(new URL('./compute.worker.ts', import.meta.url), { type: 'module' });
    w.onmessage = (e: MessageEvent<{ id: number; response: ComputeResponse }>): void => {
      const p = pending.get(e.data.id);
      pending.delete(e.data.id);
      p?.resolve(e.data.response);
    };
    w.onerror = (e: ErrorEvent): void => {
      for (const p of pending.values()) p.reject(new Error(e.message));
      pending.clear();
    };
    return w;
  };
  return {
    run: (request) =>
      new Promise<ComputeResponse>((resolve, reject) => {
        worker ??= start();
        const id = next++;
        pending.set(id, { resolve, reject });
        worker.postMessage({ id, request });
      }),
    cancel: () => {
      worker?.terminate();
      worker = undefined;
      for (const p of pending.values()) p.reject(new CancelledError());
      pending.clear();
    },
  };
}

export function createComputeClient(): ComputeClient {
  return typeof Worker === 'undefined' ? inlineClient() : workerClient();
}
