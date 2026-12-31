// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// Usage: node scripts/limitations.mjs [--check]
// Generates docs/limitaciones.md (es) and docs/limitations.en.md (en): what the app does not
// cover and why. Sources: the pending tests (`factTodo(...)` and `it.todo(...)` under tests/),
// the `scope` of each logic in logics/ (omitted, fragment, missing_sources) and the decisions of
// the plan, the [D] readings and the refuter bounds kept in docs/limitaciones-decisiones.yaml.
// Everything is grouped by topic. Deterministic, offline.

import { readFileSync, readdirSync, statSync, writeFileSync } from 'node:fs';
import { join, relative, resolve, sep } from 'node:path';
import { fileURLToPath } from 'node:url';
import { parse, parseAllDocuments } from 'yaml';

const ROOT = resolve(fileURLToPath(import.meta.url), '..', '..');

const DATA = 'docs/limitaciones-decisiones.yaml';

const byCode = (a, b) => (a < b ? -1 : a > b ? 1 : 0);

function listFiles(dir, re, out = []) {
  for (const name of readdirSync(dir).sort(byCode)) {
    const full = join(dir, name);
    if (statSync(full).isDirectory()) {
      if (name !== 'dist' && name !== 'node_modules') listFiles(full, re, out);
    } else if (re.test(name)) out.push(full);
  }
  return out;
}

const posix = (p) => relative(ROOT, p).split(sep).join('/');

const STR = String.raw`'((?:[^'\\]|\\.)*)'|"((?:[^"\\]|\\.)*)"|\x60((?:[^\x60\\]|\\.)*)\x60`;
const TODO_FACT = new RegExp(
  String.raw`\bfactTodo\(\s*(?:${STR}|([A-Za-z_]\w*))\s*,\s*(?:${STR})\s*,?\s*\)`,
  'g',
);
const TODO_IT = new RegExp(String.raw`\bit\.todo\(\s*(?:${STR})\s*,?\s*\)`, 'g');

const unescape = (s) => s.replace(/\\(.)/g, '$1');
const pick = (m, from) => unescape(m[from] ?? m[from + 1] ?? m[from + 2] ?? '');

/** Pending tests: [{file, id, reason}] in file then source order. */
export function collectTodos(root = ROOT) {
  const out = [];
  for (const full of listFiles(join(root, 'tests'), /\.test\.tsx?$/)) {
    const text = readFileSync(full, 'utf8');
    const found = [];
    for (const m of text.matchAll(TODO_FACT)) {
      const ident = m[4];
      const reason = pick(m, 5);
      if (ident === undefined) {
        found.push({ at: m.index, id: pick(m, 1), reason });
        continue;
      }
      // `for (const id of ['A', 'B'])` before the call: one entry per listed id.
      const loop = new RegExp(String.raw`for \(const ${ident} of \[([^\]]*)\]\)`, 'g');
      let ids = [ident];
      for (const l of text.slice(0, m.index).matchAll(loop)) {
        ids = [...l[1].matchAll(/'([^']*)'/g)].map((x) => x[1]);
      }
      for (const id of ids) found.push({ at: m.index, id, reason });
    }
    for (const m of text.matchAll(TODO_IT)) {
      const title = pick(m, 1);
      const cut = title.indexOf(' · ');
      const sp = title.indexOf(' (');
      if (cut >= 0)
        found.push({ at: m.index, id: title.slice(0, cut), reason: title.slice(cut + 3) });
      else {
        const colon = title.indexOf(': ');
        found.push({
          at: m.index,
          id: colon >= 0 ? title.slice(0, colon) : title.slice(0, sp >= 0 ? sp : title.length),
          reason: colon >= 0 ? title.slice(colon + 2) : title,
        });
      }
    }
    found.sort((a, b) => a.at - b.at);
    for (const f of found) out.push({ file: posix(full), id: f.id, reason: f.reason });
  }
  return out;
}

/** Logics with a `scope` (or at least a name): [{id, name, scope, file}] sorted by id. */
export function collectScopes(root = ROOT) {
  const out = [];
  for (const full of listFiles(join(root, 'logics'), /\.ya?ml$/)) {
    for (const d of parseAllDocuments(readFileSync(full, 'utf8'))) {
      const doc = d.toJS();
      if (doc === null || typeof doc !== 'object' || doc.kind !== 'logic') continue;
      const s = doc.scope;
      if (s === undefined) continue;
      const relevant =
        s.fragment === true || (s.omitted ?? []).length > 0 || (s.missing_sources ?? []).length > 0;
      if (!relevant) continue;
      out.push({
        id: String(doc.id),
        name: doc.name ?? { es: doc.id, en: doc.id },
        scope: s,
        file: posix(full),
      });
    }
  }
  return out.sort((a, b) => byCode(a.id, b.id));
}

/** The fixed data: topics, decisions, [D] readings and bounds. */
export function collectDecisions(root = ROOT) {
  return parse(readFileSync(join(root, DATA), 'utf8'));
}

/** The topic of a file: the longest prefix of its base name wins, else the last topic. */
export function topicOf(file, topics) {
  const base = file.slice(file.lastIndexOf('/') + 1);
  let best = topics[topics.length - 1];
  let len = 0;
  for (const t of topics) {
    for (const p of t.prefixes) {
      if (p.length > len && base.startsWith(p)) {
        best = t;
        len = p.length;
      }
    }
  }
  return best;
}

const T = {
  es: {
    file: 'docs/limitaciones.md',
    title: 'Limitaciones conocidas de CqenT',
    intro:
      'Este documento lo genera `scripts/limitations.mjs` (`pnpm limitations`); no se edita a mano. Dice lo que la app no cubre y por qué. Las referencias como «R9.2» o «3.2» identifican anexos y secciones del plan de trabajo interno del proyecto (no publicado).',
    summary: 'Resumen',
    summaryNote:
      'CqenT no muestra como válido lo que no puede demostrar o decidir: fuera de sus cotas responde «desconocido» o avisa. Cuentas por tema:',
    columns: [
      'Tema',
      'Para v1.2',
      'Sin fuente o solo documentado',
      'Pendientes',
      'Lógicas parciales',
    ],
    postponed: 'Para v1.2 o después',
    postponedIntro: 'Decisiones del plan que dejan algo fuera de esta versión.',
    noSource: 'Sin fuente o solo documentado',
    noSourceTitle: 'No es posible con las fuentes disponibles',
    docOnlyTitle: 'Solo documentado, sin implementar',
    derived: 'Reglas y lecturas propias [D]',
    derivedIntro:
      'Elementos de las lógicas de la Tanda 5 que la fuente no imprime así: son reconstrucciones o lecturas nuestras, y la interfaz las rotula [D].',
    bounds: 'Cotas de los refutadores',
    boundsIntro:
      'Más allá de estas cotas la app no enumera: responde «desconocido» o avisa, y nunca «válido» por omisión.',
    pending: 'Resultados de la literatura pendientes',
    pendingIntro:
      'Casos registrados como pendientes (`todo`) en los tests, por tema y archivo, con su identificador y motivo.',
    scopes: 'Alcance de cada lógica',
    scopesIntro: 'Lógicas definidas solo en parte, con lo omitido y las fuentes que faltan.',
    fragment: 'Fragmento: la definición cubre solo una parte de la lógica de la fuente.',
    omitted: 'Omitido',
    missing: 'Fuentes que faltan',
    none: 'Ninguno.',
  },
  en: {
    file: 'docs/limitations.en.md',
    title: 'Known limitations of CqenT',
    intro:
      'This document is generated by `scripts/limitations.mjs` (`pnpm limitations`); do not edit it by hand. It says what the app does not cover and why. References such as "R9.2" or "3.2" identify annexes and sections of the internal work plan of the project (not published). The reasons of pending tests are kept as written in the source (Spanish or English).',
    summary: 'Summary',
    summaryNote:
      'CqenT does not show as valid what it cannot prove or decide: beyond its bounds it answers "unknown" or warns. Counts by topic:',
    columns: ['Topic', 'For v1.2', 'No source or documented only', 'Pending', 'Partial logics'],
    postponed: 'For v1.2 or later',
    postponedIntro: 'Decisions of the plan that leave something out of this version.',
    noSource: 'No source or documented only',
    noSourceTitle: 'Not possible with the sources at hand',
    docOnlyTitle: 'Documented only, not implemented',
    derived: 'Our own rules and readings [D]',
    derivedIntro:
      'Items of the batch 5 logics that the source does not print as such: they are our reconstructions or readings, and the interface labels them [D].',
    bounds: 'Bounds of the refuters',
    boundsIntro:
      'Beyond these bounds the app does not enumerate: it answers "unknown" or warns, and never "valid" by default.',
    pending: 'Pending results from the literature',
    pendingIntro:
      'Cases registered as pending (`todo`) in the tests, by topic and file, with identifier and reason.',
    scopes: 'Scope of each logic',
    scopesIntro:
      'Logics defined only in part, with what is omitted and the sources that are missing.',
    fragment: 'Fragment: the definition covers only part of the logic of the source.',
    omitted: 'Omitted',
    missing: 'Missing sources',
    none: 'None.',
  },
};

const clean = (s) => String(s).replace(/\s+/g, ' ').trim();
const code = (s) => '`' + clean(s).replace(/`/g, "'") + '`';

/** The text of the document for one language. */
export function render(lang, todos, scopes, data) {
  const t = T[lang];
  const { topics } = data;
  const of = (file) => topicOf(file, topics).id;
  const L = [];
  const list = (items) => {
    for (const i of items) L.push(`- ${clean(i[lang])} (${i.ref})`);
    L.push('');
  };
  // one `###` per topic that has items
  const byTopic = (items, idOf, emit) => {
    for (const topic of topics) {
      const mine = items.filter((x) => idOf(x) === topic.id);
      if (mine.length === 0) continue;
      L.push(`### ${topic[lang]}`, '');
      emit(mine);
    }
  };
  const gaps = [...data.no_source, ...data.doc_only];

  L.push(`# ${t.title}`, '', t.intro, '');
  L.push(`## 1. ${t.summary}`, '', t.summaryNote, '');
  L.push(`| ${t.columns.join(' | ')} |`, `|${' --- |'.repeat(t.columns.length)}`);
  for (const topic of topics) {
    const n = [
      data.postponed.filter((x) => x.topic === topic.id).length,
      gaps.filter((x) => x.topic === topic.id).length,
      todos.filter((x) => of(x.file) === topic.id).length,
      scopes.filter((x) => of(x.file) === topic.id).length,
    ];
    if (n.some((v) => v > 0)) L.push(`| ${topic[lang]} | ${n.join(' | ')} |`);
  }
  L.push('');

  L.push(`## 2. ${t.postponed}`, '', t.postponedIntro, '');
  byTopic(data.postponed, (x) => x.topic, list);

  L.push(`## 3. ${t.noSource}`, '');
  L.push(`### ${t.noSourceTitle}`, '');
  list(data.no_source);
  L.push(`### ${t.docOnlyTitle}`, '');
  list(data.doc_only);

  L.push(`## 4. ${t.derived}`, '', t.derivedIntro, '');
  list(data.derived);

  L.push(`## 5. ${t.bounds}`, '', t.boundsIntro, '');
  for (const i of data.bounds) L.push(`- ${clean(i[lang])}`);
  L.push('');

  L.push(`## 6. ${t.pending}`, '', t.pendingIntro, '');
  if (todos.length === 0) L.push(t.none, '');
  byTopic(
    todos,
    (x) => of(x.file),
    (mine) => {
      for (const file of [...new Set(mine.map((x) => x.file))]) {
        const here = mine.filter((x) => x.file === file);
        L.push(`#### ${code(file)} (${here.length})`, '');
        for (const d of here) L.push(`- ${code(d.id)}: ${clean(d.reason)}`);
        L.push('');
      }
    },
  );

  L.push(`## 7. ${t.scopes}`, '', t.scopesIntro, '');
  if (scopes.length === 0) L.push(t.none, '');
  byTopic(
    scopes,
    (x) => of(x.file),
    (mine) => {
      for (const s of mine) {
        L.push(`#### ${clean(s.name[lang] ?? s.name.es)} (${code(s.id)})`, '');
        if (s.scope.fragment === true) L.push(`- ${t.fragment}`);
        if (s.scope[lang] !== undefined) L.push(`- ${clean(s.scope[lang])}`);
        if ((s.scope.omitted ?? []).length > 0) {
          L.push(`- ${t.omitted}: ${s.scope.omitted.map(clean).join('; ')}.`);
        }
        if ((s.scope.missing_sources ?? []).length > 0) {
          L.push(`- ${t.missing}: ${s.scope.missing_sources.map(clean).join('; ')}.`);
        }
        L.push('');
      }
    },
  );
  return L.join('\n');
}

/** Both documents: {path: text}. */
export function generate(root = ROOT) {
  const todos = collectTodos(root);
  const scopes = collectScopes(root);
  const data = collectDecisions(root);
  return {
    [T.es.file]: render('es', todos, scopes, data),
    [T.en.file]: render('en', todos, scopes, data),
  };
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const docs = generate();
  for (const [rel, text] of Object.entries(docs)) {
    writeFileSync(join(ROOT, rel), text);
    console.log(`limitations: ${rel} (${text.split('\n').length} lines)`);
  }
}
