PASS

# Audit finale avversariale della formalizzazione Navier–Stokes

## Sintesi fail-closed

La revisione ha cercato attivamente scorciatoie nella proof closure, errori di
varianza, difetti nella trascrizione del PDF, uso improprio dell'integrale Lean,
drift dei commit e provenance non dimostrata. Non è stata trovata una
discrepanza sostanziale capace di falsificare la catena formale.

Sono però emersi due difetti reali nel rapporto precedente:

1. `NAVIER_STOKES_AUDIT.md:84` e `AUDIT_CHECKPOINT.md:45` attribuiscono landrun
   a `leanprover/landrun`. È falso: checkout, `go.mod` e metadati incorporati nel
   binario indicano letteralmente `github.com/zouuup/landrun`.
2. La dichiarazione che i pin degli strumenti derivino dalla configurazione
   SECURITY di lean-eval non è dimostrata dagli artefatti del run. La versione
   corrente di quel documento usa pin diversi. Questa affermazione non è stata
   usata nel presente verdetto: le identità effettive sono state ricostruite da
   checkout, metadati binari, hash e da un nuovo run con override assoluti.

Questi sono errori di documentazione/provenance del precedente audit, non un
controesempio ai theorem. Il nuovo rerun Comparator ha usato esplicitamente i
due binari identificati e si è chiuso con exit code 0.

Baseline effettivamente verificata:

| componente | identità verificata |
|---|---|
| OpenAI | `8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538` |
| Lean | `v4.34.0-rc2`, commit `6a10ac8c22beadecabdbb0919c2b50214762f91d` |
| Mathlib | `85e3a25e006c35636f0e53b0e9296caca2685bc0` |
| Comparator | `19e111e2141cf333c7daff0f64c5f24acc91dd2e` |

Evidenza: `audit-openai/lean-toolchain:1`,
`audit-openai/lake-manifest.json:4-23`, il `git rev-parse HEAD` del checkout e
`audit-artifacts/logs/redteam-openai-target-check.log`.

## A. OpenAI proof kernel-verified

### Evidenza

La catena statica R³ è:

- `R3CompactCandidate.selected_compact_candidate` estrae il witness costruito:
  `NavierStokes/R3ActualCandidate.lean:18-21`;
- `ComparatorR3Theorem` lo passa a `option_C_of_compact_candidate`:
  `NavierStokes/ComparatorR3Theorem.lean:19-42`;
- il theorem risultante è esposto dal bridge e poi dalla Solution:
  `NavierStokes/ComparatorSolution.lean:16-20`.

La catena periodica è:

- `ActualCandidateAssembly.selected_candidate` deriva da `selected_witness`:
  `NavierStokes/ActualCandidateAssembly.lean:1177-1185`;
- `ComparatorTheorem` usa esattamente quel theorem:
  `NavierStokes/ComparatorTheorem.lean:26-54`;
- `ComparatorSolution` espone il risultato:
  `NavierStokes/ComparatorSolution.lean:23-27`.

Una scansione dell'intero albero `audit-openai/NavierStokes/`—un sovrainsieme
della proof closure—non ha trovato dichiarazioni `sorry`, `admit`, `sorryAx`,
`axiom`, `opaque`, `unsafe`, `extern`, `implemented_by`, `native_decide`,
`Lean.ofReduceBool`, `initialize`, `#eval` o `run_tac` utilizzabili come
scorciatoia. Nessun file `NavierStokes` importa `ComparatorChallenges`.

I soli `sorry` Navier–Stokes sono i due buchi intenzionali della Challenge in
`ComparatorChallenges/NavierStokes.lean:277,284`. La Solution li deriva dal
bridge e non importa la Challenge (`ComparatorSolution.lean:1-2`).

Il controllo diretto corrente dei target restituisce:

```text
'NavierStokes.Comparator.navier_stokes_breakdown_R3'
  depends on axioms: [propext, Classical.choice, Quot.sound]
'NavierStokes.Comparator.navier_stokes_breakdown_periodic'
  depends on axioms: [propext, Classical.choice, Quot.sound]
```

Evidenza: `audit-artifacts/logs/redteam-openai-target-check.log`.

### Controesempio cercato

È stata cercata un'importazione del theorem Challenge, un assioma occulto o
metaprogrammazione con effetti collaterali; nessuna occorrenza operativa è stata
trovata. Le parole “axiom”, “opaque” ed “external” trovate nei commenti non sono
dichiarazioni Lean.

### Confidenza e trust residua

- Confidenza: **alta**.
- Trust residua: correttezza/consistenza del kernel Lean e dei tre assiomi
  standard ammessi; correttezza delle primitive Mathlib usate.

## B. OpenAI proof soddisfa esattamente il Comparator statement

### Evidenza

`ComparatorChallenges/NavierStokes.json:2-13` specifica letteralmente:

- `solution_module = NavierStokes.ComparatorSolution`;
- esattamente i theorem R³ e periodico;
- `enable_nanoda = true`;
- allowlist `propext`, `Quot.sound`, `Classical.choice`.

Il log storico completo registra build separata della Challenge, export, build
della Solution (9342 job), export, nanoda, kernel Lean e successo in
`audit-artifacts/logs/comparator-systemd.log:1-599`; l'exit file contiene `0`.

In questa revisione Comparator è stato anche rieseguito con:

- checkout pulito a livello di sorgenti al commit OpenAI richiesto;
- `COMPARATOR_NANODA` e `COMPARATOR_LANDRUN` impostati a path assoluti dei
  binari hashati;
- config ufficiale `ComparatorChallenges/NavierStokes.json`.

Il rerun ha riutilizzato/replayed gli artefatti Lake già costruiti; non viene
presentato come rebuild da zero. Ha però ripetuto entrambi gli export e i due
kernel. Le fasi e gli esiti sono in
`audit-artifacts/logs/redteam-comparator-rerun.log:1-17`; exit code `0`.

### Controesempio cercato

Comparator al pin esaminato lascia `.lake` scrivibile durante la build e non
isola ogni figlio in un PID namespace (`Comparator/Main.lean:114-150`). È una
superficie teorica di race/tampering nota per submission ostili. Non è stato
trovato un exploit nella source closure OpenAI: manca qualsiasi inizializzatore,
process spawn, `unsafe` o altro codice con cui attivare la race. Inoltre
l'ambiente esportato è stato accettato sia da nanoda sia dal replay del kernel
Lean. Non esiste quindi un controesempio applicabile a questo checkout.

### Confidenza e trust residua

- Confidenza: **alta**.
- Trust residua: implementazione Comparator/lean4export e assenza di un exploit
  non rilevato; il doppio kernel riduce, ma non elimina logicamente, la TCB.

## C. Comparator statement implica un Clay statement formalizzato indipendentemente

### Indipendenza e import closure

`Gap.lean:1-2` importa direttamente solo `ClaySpec` e
`NavierStokes.ComparatorDefinitions`. Quest'ultimo importa solo Mathlib
(`ComparatorDefinitions.lean:20`). Non entra transitivamente alcun bridge,
theorem di soluzione, candidate assembly, uniqueness o blow-up OpenAI.

### Varianza logica

Da `¬ ComparatorSolution` si può dedurre `¬ ClaySolution` solo disponendo di:

```text
Comparator admissible data → Clay admissible data
Clay solution              → Comparator solution
```

La seconda freccia deve essere Clay→Comparator: una ipotetica soluzione Clay
viene trasformata in una soluzione Comparator, contraddicendo la non-esistenza
Comparator. La direzione opposta non sarebbe sufficiente.

Il codice implementa la direzione corretta:

- dati R³ e periodici: `Gap.lean:274-303`;
- soluzioni R³ e periodiche: `Gap.lean:543-597`;
- uso contraddittorio nei theorem finali: `Gap.lean:619-639`.

### Equivalenze controllate

| corrispondenza | proof nel Gap | esito avversariale |
|---|---|---|
| parole coordinate ↔ jet di Fréchet | `31-84` | ordine e lunghezza coerenti |
| valutazione jet ≤ operator norm | `86-172` | tutte le direzioni hanno norma 1 |
| divergenza trace ↔ diagonale | `184-194`, `494-509` | indice componente/direzione coincide |
| decadimento (4) | `196-211` | ordine `length α`; rpow naturale corretto |
| decadimento (5) | `223-246` | dominio, spazio/tempo e denominatore corretti |
| decadimento (9) | `248-272` | usa `|t|=t` solo sotto `t≥0` |
| slice spaziali/temporali | `305-348` | `fderivWithin` e `derivWithin` sul dominio giusto |
| Laplaciano | `369-416` | due derivate sullo stesso indice, somma su Fin 3 |
| gradiente pressione | `418-432` | segno gestito nell'equazione finale |
| convezione | `467-492` | `Σⱼuⱼ∂ⱼuᵢ = (Du·u)ᵢ` |
| PDE vettoriale | `525-541` | viscosità, segni e forza coincidono |
| currying/uncurrying | `213-221`, `511-523` | uguaglianze definizionali |
| periodicità | `288-303`, `571-597` | include esplicitamente la pressione |
| MemLp/energia | `543-569` | direzione `MemLp vector → MemLp norm`; stesso bound |

### Theorem finali

La ricompilazione sequenziale corrente di ClaySpec, Gap e Adapter ha exit 0.
I theorem:

```text
SemanticGap.ComparatorOptionC_to_ClayOptionC
SemanticGap.ComparatorOptionD_to_ClayOptionD
```

usano soltanto `[propext, Classical.choice, Quot.sound]` e non contengono
placeholder. Evidenza:
`audit-artifacts/logs/redteam-semantic-gap-fresh-chain.log:1-2` e
`redteam-final-source-scans.log`.

### Controesempio cercato

Sono stati cercati errori di indice, permutazione, segno della pressione,
derivata bilaterale al bordo, norma del prodotto spazio-tempo e varianza
logica. Nessuno sopravvive alle uguaglianze tipate sopra.

### Confidenza e trust residua

- Confidenza: **alta**.
- Trust residua: le scelte umane di ClaySpec discusse in E; il theorem del Gap
  garantisce solo l'implicazione verso quella specifica formalizzazione.

## D. Composizione end-to-end OpenAI → ClaySpec

### Evidenza

`Adapter.lean` è separato. Solo qui entra
`NavierStokes.ComparatorSolution` (`Adapter.lean:1-2`). I target OpenAI vengono
chiusi universalmente in `Adapter.lean:13-19` e composti col Gap in
`Adapter.lean:21-25`.

La ricompilazione corrente riporta per entrambi:

```text
[propext, Classical.choice, Quot.sound]
```

Evidenza: `redteam-semantic-gap-fresh-chain.log:3-4`.

### Controesempio cercato

È stato controllato che l'adapter non ridefinisca ClayOption, non assuma i
theorem e non entri nella specifica indipendente. Nessun controesempio trovato.

### Confidenza e trust residua

- Confidenza: **alta**.
- Trust residua: unione delle TCB di A–C.

## E. Fedeltà umana Clay PDF → ClaySpec

### Fonte normativa verificata direttamente

Il PDF è stato riscaricato durante questa revisione da
`https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf`.
Il file corrente è byte-identico a `audit-artifacts/clay-navierstokes.pdf`:

```text
c1b5f27b1a64705cfaf1afceea513db5deedca8a18ca56ab32e7f86445a06d0c
```

Il confronto seguente è stato eseguito sulle pagine renderizzate 1, 2 e 6 del
PDF, non sulla documentazione dell'audit e non sul bridge.

### Controllo clausola per clausola

| PDF Fefferman | ClaySpec | esito |
|---|---|---|
| `n=3` in (C)/(D), PDF p.2 | `R3`, `Fin 3`, linee 28-33 | fedele |
| “Take ν>0. Then there exist…”, p.2 | `∀ν, 0<ν → ∃u₀,∃f`, 215-226 | ordine fedele |
| equazione (1), p.1 | 111-114 | componenti, convezione, `νΔ`, `-∂p`, `+f` corretti |
| incomprimibilità (2), p.1 | 98-100, 116-118 | somma diagonale corretta |
| dato iniziale (3), p.1 | 120-122 | fedele |
| decadimento (4), p.1 | 133-138 | tutte le derivate/parole e tutti i K naturali |
| forza (5), p.1 | 140-145 | α, m, K; `1+‖x‖+t`; `t≥0` |
| regolarità (6), p.1 | 49-55, 174-181 | smoothness con TB1 |
| energia uniforme (7), p.1 | 163-171 | un solo C per tutti i tempi, più guardia MemLp |
| dati periodici (8), pp.1-2 | 147-152, 204-210 | u₀ e f periodici |
| forza periodica (9), p.2 | 154-159 | uniformità spaziale e `1+|t|` |
| velocità periodica (10), p.2 | 187-195 | fedele |
| regolarità (11), p.2 | 187-195 | u e p smooth |
| errata pressione, PDF p.6 | 183-195 | periodicità di p esplicita |
| negazione di ogni soluzione (C)/(D), p.2 | 215-226 | struttura logica fedele |

### Stress test energia

Il Bochner integral Lean è definito come zero quando la funzione non è
integrabile (`Mathlib/MeasureTheory/Integral/Bochner/Basic.lean:202-204`). Perciò
la traduzione ingenua della sola disequazione sarebbe sbagliata: per esempio una
funzione costante non-L² avrebbe integrale Lean zero e potrebbe soddisfare
artificialmente `∫‖u‖²<C`.

L'aggiunta di `MemLp` in `ClaySpec.lean:168-171` elimina precisamente questo
controesempio. Sotto la smoothness di ClaySpec, la slice spaziale è continua e
quindi fortemente misurabile; Mathlib prova
`MemLp f 2 ↔ Integrable (fun x => ‖f x‖^2)` in
`Mathlib/MeasureTheory/Function/L2Space.lean:45-48`. Questa equivalenza è stata
anche ricompilata appositamente con exit 0
(`redteam-energy-equivalence.exit`). MemLp non altera quindi il significato
matematico ordinario di (7); impedisce soltanto il valore “junk” del formalismo.

### Trust boundary stress-testate

1. **TB1 — bordo `t=0`.** `ContDiffOn ℝ ∞` richiede derivate within continue di
   ogni ordine. Sul semispazio, che è convex e `UniqueDiffOn`, la derivata al
   bordo è determinata dai punti interni ed equivale alla consueta smoothness
   one-sided/up-to-boundary. È una lettura matematica ragionevole di
   `C∞(ℝ³×[0,∞))`; non rende la derivata temporale bilaterale.
2. **TB2 — multiindici.** Le liste `Fin 3` contengono ogni ripetizione e ogni
   derivata mista; `mixedWord` aggiunge esattamente m direzioni temporali
   (`ClaySpec.lean:70-86`). La quantificazione su tutte le parole è, alla
   lettera, almeno forte quanto quella sui multiindici canonici. Sotto C∞ le
   permutazioni danno le stesse derivate. Non è stato trovato un gap sostanziale.
3. **TB3 — norma vettoriale.** La norma di `EuclideanSpace ℝ (Fin 3)` è la
   norma euclidea. È la lettura standard di `|vector|` nel PDF. In dimensione
   finita è equivalente alle stime componente per componente, cambiando solo C.
4. **TB4 — dominio di K.** ClaySpec usa `K : ℕ`, mentre il PDF dice “any K”
   senza dichiararne il tipo. La convenzione PDE è K intero nonnegativo. Anche
   leggendo K reale positivo, le due famiglie di stime sono equivalenti usando
   il ceiling perché le basi dei denominatori sono ≥1. Residuo basso.
5. **TB5 — `dx`.** `volume` sulla struttura euclidea è usato per il Lebesgue
   measure del PDF. Una diversa normalizzazione costante non cambierebbe
   finitezza o boundedness uniforme perché C è esistenziale. Residuo basso.
6. **TB6 — energia Lean.** La coppia MemLp + integrale è la rappresentazione
   fedele della finitezza dell'integrale ordinario, come verificato sopra.

### Freeze integrity

`CLAY_SPEC_FREEZE.md:4-17` conserva l'hash iniziale ma non una copia del sorgente
iniziale: la cronologia “prima del confronto” non è quindi verificabile
indipendentemente dal solo hash. Questo riduce la confidenza procedurale, non
quella nel confronto diretto finale col PDF.

La correzione dichiarata è semanticamente giusta. Nel tipo di ordine Mathlib
`ℕ∞ω`, `⊤` è definizionalmente `ω` (analiticità), mentre `∞ ≠ ω`; la verifica è
compilata in `redteam-freeze-notation-check.log:1-2`. Il PDF richiede C∞, non
analiticità. Sostituire `⊤` con `∞` corregge dunque il testo verso Fefferman; non
è una modifica normativa inventata per Comparator.

### Confidenza e trust residua

- Confidenza: **medio-alta**, inferiore ai theorem kernel-checked perché la
  mappatura PDF→Lean resta inevitabilmente umana.
- Controesempio effettivo: solo alla traduzione *senza* MemLp; ClaySpec lo
  esclude.
- Trust residua: TB1–TB6 e l'impossibilità di provare dal solo hash l'ordine
  cronologico del freeze.

## F. Trusted Computing Base / provenance

### Identità letterali

#### nanoda

- checkout origin effettivo: `https://github.com/robsimmons/nanoda_lib.git`;
- HEAD: `68d5ca9db226849b41a6fff59d796ff19d0a8840`;
- `Cargo.toml` package/version: `nanoda_lib 0.4.6-beta`;
- il campo `repository` del package e l'help incorporato indicano invece
  `https://github.com/ammkrn/nanoda_lib`;
- binary SHA-256:
  `4882c99d05ecae39e2b57568c9e3b8edf42c102067a93f6c4178911eedd5e9de`.

La nomenclatura non viene normalizzata: il binario è stato costruito dal clone
`robsimmons` al commit indicato, mentre il codice si identifica come progetto
upstream `ammkrn`.

#### landrun

- origin e modulo effettivi: `https://github.com/zouuup/landrun.git`;
- HEAD: `5ed4a3db3a4ad930d577215c6b9abaa19df7f99f`;
- CLI version string: `0.1.15`;
- metadato Go incorporato:
  `v0.1.16-0.20251001204025-5ed4a3db3a4a`, con
  `vcs.revision=5ed4a3...` e `vcs.modified=false`;
- binary SHA-256:
  `37853e85ddebf3f72435b9eb0b9dbd3463e170e206af6c16c29d435165b9af98`.

La precedente attribuzione `leanprover/landrun` è smentita direttamente dai
metadati del binario e deve essere corretta.

### TCB classificata

- **Normativa umana:** PDF Clay scaricato e hashato; interpretazioni TB1–TB6.
- **Kernel primaria:** Lean `6a10ac...`, Mathlib pinned, assiomi consentiti.
- **Statement equality:** Comparator `19e111...` e lean4export pinned dal
  manifest.
- **Kernel secondaria:** nanoda identificato sopra.
- **Isolamento, non logica matematica:** landrun e sistema operativo. Un difetto
  di landrun può compromettere l'integrità del workflow ostile, non creare da
  solo una prova accettata dal doppio kernel.

Il file `redteam-comparator-rerun-provenance.md` registra path assoluti e hash
del rerun. La provenance “questi pin provenivano proprio da una specifica
versione SECURITY di lean-eval” resta **non dimostrata e non necessaria** al
verdetto corrente.

### Confidenza e trust residua

- Confidenza sulle identità correnti: **alta**.
- Confidenza sulla vecchia descrizione di provenance: **bassa/negata** per
  landrun; il presente rapporto la sostituisce.
- Trust residua: supply chain iniziale del clone, toolchain di compilazione dei
  binari e implementazione dei kernel. Nanoda fornisce diversità, non
  indipendenza assoluta da tutte le componenti dell'export pipeline.

## Build globale

`audit-artifacts/logs/lake-build-global.log:1380` termina con:

```text
Build completed successfully (11251 jobs).
```

`lake-build-global.exit` contiene `0`. I quattro warning `sorry` del log
provengono esclusivamente dalle Challenge Navier–Stokes ed Euler; nessun
placeholder proviene dalla proof closure o dagli audit file.

## Conclusione tecnica massima

Al commit OpenAI verificato, i theorem formalizzati e accettati da
Lean/Comparator/nanoda implicano le alternative (C) e (D) della
`ClaySpec.lean` indipendente, e la revisione non ha identificato una discrepanza
sostanziale fra tale ClaySpec e il testo Fefferman, salvo le trust boundary
esplicitamente documentate.

Questa conclusione non dichiara accettazione da parte del Clay Mathematics
Institute e non dichiara assegnazione del Millennium Prize.
