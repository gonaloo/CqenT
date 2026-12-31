// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import react from '@vitejs/plugin-react';
import { defineConfig } from 'vite';

// The web build is a static site in dist/ (also the frontend of the Tauri desktop app).
export default defineConfig({
  plugins: [react()],
  publicDir: 'ui/public',
  base: './',
  clearScreen: false,
  server: { port: 5173, strictPort: true },
  worker: { format: 'es' },
  build: { outDir: 'dist', target: 'es2022', chunkSizeWarningLimit: 2500 },
});
