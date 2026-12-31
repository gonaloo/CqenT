// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The desktop shell of CqenT: a window around the web interface built by Vite (../dist).
// All the logic lives in the TypeScript core; nothing is computed here.

#[cfg_attr(mobile, tauri::mobile_entry_point)]
pub fn run() {
    tauri::Builder::default()
        .run(tauri::generate_context!())
        .expect("error while running the CqenT desktop application");
}
