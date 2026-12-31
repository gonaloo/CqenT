// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

import { useMemo, useState } from 'react';
import { ATTRIBUTION } from './attribution';
import { About } from './components/About';
import { Header } from './components/Header';
import type { Page } from './components/Header';
import { LogicSelect } from './components/LogicSelect';
import { useI18n } from './i18n';
import { buildRegistry } from './registry';
import { defaultLogicId } from './lib/defaults';
import { NO_NAMES } from './lib/names';
import type { NamesEnv } from './lib/names';
import { loadUserTexts, saveUserTexts } from './session';
import { BuilderPage } from './pages/Builder';
import { ParadoxesPage } from './pages/Paradoxes';
import { ProverPanel } from './pages/Prover';
import { SwitchesPage } from './pages/Switches';
import { WhereValidPage } from './pages/WhereValid';
import { YamlEditorPage } from './pages/YamlEditor';
import { createComputeClient } from './worker/client';
import type { ComputeClient } from './worker/client';

export function App(props: {
  readonly client?: ComputeClient;
  readonly initialUserTexts?: Record<string, string>;
}) {
  const { t } = useI18n();
  const client = useMemo(() => props.client ?? createComputeClient(), [props.client]);
  const [page, setPage] = useState<Page>('prover');
  const [aboutOpen, setAboutOpen] = useState(false);
  const [userTexts, setUserTexts] = useState<Readonly<Record<string, string>>>(
    () => props.initialUserTexts ?? loadUserTexts(),
  );
  // null: nothing chosen yet, the default of the data is shown
  const [logicId, setLogicId] = useState<string | null>(null);
  // the names declared (V5): one environment for the prover, the builder and the table
  const [names, setNames] = useState<NamesEnv>(NO_NAMES);
  // what the builder hands over to the table and to the prover (a new seed remounts the page)
  const [tableSeed, setTableSeed] = useState({ text: '', n: 0 });
  const [proverSeed, setProverSeed] = useState({ goal: '', n: 0 });

  const built = useMemo(() => {
    try {
      return { reg: buildRegistry(userTexts), error: null as string | null };
    } catch (e) {
      // a broken user definition must not take the whole application down
      return { reg: buildRegistry({}), error: e instanceof Error ? e.message : String(e) };
    }
  }, [userTexts]);
  const reg = built.reg;
  const current = logicId !== null && reg.hasLogic(logicId) ? logicId : defaultLogicId(reg);

  const save = (name: string, text: string): void => {
    const next = { ...userTexts, [name]: text };
    setUserTexts(next);
    saveUserTexts(next);
  };
  const remove = (name: string): void => {
    const { [name]: _gone, ...rest } = userTexts;
    setUserTexts(rest);
    saveUserTexts(rest);
  };

  return (
    <div className="app">
      <Header page={page} onPage={setPage} onAbout={() => setAboutOpen(true)} />
      <main>
        {built.error !== null && (
          <div className="notice notice-error" role="alert">
            {t('app.userError', { message: built.error })}
          </div>
        )}
        <div hidden={page !== 'prover' && page !== 'builder'}>
          <LogicSelect reg={reg} value={current} onChange={setLogicId} />
        </div>
        <div hidden={page !== 'prover'}>
          <ProverPanel
            key={`${current}|${JSON.stringify(userTexts)}|${proverSeed.n}`}
            reg={reg}
            logicId={current}
            extras={userTexts}
            client={client}
            initialGoal={proverSeed.goal}
            names={names}
            onNames={setNames}
          />
        </div>
        <div hidden={page !== 'builder'}>
          <BuilderPage
            key={`${current}|${JSON.stringify(userTexts)}`}
            reg={reg}
            logicId={current}
            names={names}
            onNames={setNames}
            onOpenTable={(text) => {
              setTableSeed((s) => ({ text, n: s.n + 1 }));
              setPage('table');
            }}
            onOpenProver={(text) => {
              setProverSeed((s) => ({ goal: text, n: s.n + 1 }));
              setPage('prover');
            }}
          />
        </div>
        <div hidden={page !== 'table'}>
          <WhereValidPage
            key={`table|${tableSeed.n}`}
            reg={reg}
            extras={userTexts}
            client={client}
            initialText={tableSeed.text}
            initialLanguage={current}
            names={names}
            onNames={setNames}
          />
        </div>
        <div hidden={page !== 'switches'}>
          <SwitchesPage reg={reg} userTexts={userTexts} onSave={save} client={client} />
        </div>
        <div hidden={page !== 'paradoxes'}>
          <ParadoxesPage reg={reg} />
        </div>
        <div hidden={page !== 'yaml'}>
          <YamlEditorPage userTexts={userTexts} onSave={save} onRemove={remove} />
        </div>
      </main>
      <footer className="app-footer">
        <span data-testid="footer-attribution">{ATTRIBUTION}</span>
      </footer>
      {aboutOpen && <About onClose={() => setAboutOpen(false)} />}
    </div>
  );
}
