// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import { compute } from './compute';
import type { ComputeRequest, ComputeResponse } from './protocol';

type Incoming = { readonly id: number; readonly request: ComputeRequest };
type Outgoing = { readonly id: number; readonly response: ComputeResponse };

const scope = self as unknown as {
  onmessage: ((e: MessageEvent<Incoming>) => void) | null;
  postMessage: (m: Outgoing) => void;
};

scope.onmessage = (e: MessageEvent<Incoming>): void => {
  const { id, request } = e.data;
  let response: ComputeResponse;
  try {
    response = compute(request);
  } catch (err) {
    response = {
      kind: 'error',
      error: { kind: 'other', message: err instanceof Error ? err.message : String(err) },
    };
  }
  scope.postMessage({ id, response });
};
