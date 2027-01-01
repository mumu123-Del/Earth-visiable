[English](README.md) · [Français](README.fr.md) · [Italiano](README.it.md) · [中文](README.zh-CN.md) · [العربية](README.ar.md) · [Русский](README.ru.md) · [Deutsch](README.de.md) · [Español](README.es.md) · [한국어](README.ko.md) · [日本語](README.ja.md) · [Português](README.pt.md)


<p align="center">
  <a href="https://openai.com/index/navier-stokes-solution/">
    <img src="https://images.ctfassets.net/kftzwdyauwt9/75EbpsuBOy5LbUgCppWXD1/88da8c19dcf76d6f4f8fd7485dcb6346/navier-stokes-light-master.png?w=1920&q=80&fm=webp" alt="OpenAI Navier–Stokes vortex visualization" width="920">
  </a>
</p>

<p align="center"><em>Visualizzazione OpenAI del meccanismo a vortice descritto nell'annuncio Navier–Stokes. <a href="https://openai.com/index/navier-stokes-solution/">OpenAI source</a>.</em></p>

# Guida per non programmatori alla verifica del risultato formale Navier–Stokes di OpenAI

> **Non serve conoscere la programmazione, Lean o la matematica avanzata dei fluidi per capire che cosa viene controllato qui.** Questa pagina parte da zero e propone poi tre livelli di verifica: un controllo delle evidenze in 5 minuti, una ricompilazione autonoma in circa 30 minuti e una riproduzione completa.

## Prova upstream sottoposta ad audit

- Repository ufficiale: [`openai/NavierStokesAndEuler`](https://github.com/openai/NavierStokesAndEuler)
- Commit esatto sottoposto ad audit: [`8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538`](https://github.com/openai/NavierStokesAndEuler/commit/8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538)
- Pagina ufficiale OpenAI: [On the Navier–Stokes Millennium Prize Problem](https://openai.com/index/navier-stokes-solution/)

Questa repository è un audit indipendente della prova formale OpenAI al commit esatto indicato sopra. Non è una repository ufficiale OpenAI.


## 🔎 Verifica rapidamente il risultato

Se vuoi controllare subito le evidenze più importanti, parti da questi file:

| | File |
|---|---|
| **Audit avversariale finale** | [`FINAL_RED_TEAM_AUDIT.md`](FINAL_RED_TEAM_AUDIT.md) |
| **Audit tecnico completo** | [`NAVIER_STOKES_AUDIT.md`](NAVIER_STOKES_AUDIT.md) |
| **Confronto clausola per clausola Clay ↔ Comparator** | [`semantic-gap-audit/CLAUSE_COMPARISON.md`](semantic-gap-audit/CLAUSE_COMPARISON.md) |
| **Specifica Clay indipendente** | [`semantic-gap-audit/ClaySpec.lean`](semantic-gap-audit/ClaySpec.lean) |
| **Ponte semantico indipendente** | [`semantic-gap-audit/Gap.lean`](semantic-gap-audit/Gap.lean) |
| **Composizione end-to-end OpenAI → Clay** | [`semantic-gap-audit/Adapter.lean`](semantic-gap-audit/Adapter.lean) |
| **Transcript Comparator + nanoda + kernel Lean** | [`audit-artifacts/logs/comparator-systemd.log`](audit-artifacts/logs/comparator-systemd.log) |
| **Exit code del build globale** | [`audit-artifacts/logs/lake-build-global.exit`](audit-artifacts/logs/lake-build-global.exit) |


## Partiamo da zero: che cos'è il problema di Navier–Stokes?

Le equazioni di Navier–Stokes sono equazioni matematiche usate per descrivere il movimento dei fluidi. In modo molto semplificato, descrivono come cambiano nel tempo grandezze come la velocità e la pressione di un fluido.

La parte famosa e difficile non è scrivere le equazioni. La domanda è se, in tre dimensioni spaziali, dati iniziali sufficientemente regolari producano sempre una soluzione che rimane regolare per tutto il futuro oppure se possa avvenire una vera **singolarità**, cioè un breakdown della soluzione regolare.

Questo è uno dei **Millennium Prize Problems** del Clay Mathematics Institute. Lo statement ufficiale scritto da Charles Fefferman presenta diverse alternative ammissibili. La formalizzazione OpenAI presa in esame qui mira alle due alternative di **breakdown**, tradizionalmente chiamate **(C)** e **(D)**:

- **(C)** riguarda lo spazio intero `ℝ³` e una classe di soluzioni con energia uniformemente limitata;
- **(D)** riguarda il caso periodico, cioè il toro tridimensionale `ℝ³/ℤ³`.

Quindi “risolvere il problema” in questo contesto non significa calcolare una particolare simulazione di un fluido. Significa dimostrare un'affermazione matematica generale: che si possono scegliere dati lisci ammissibili per i quali la soluzione globale liscia richiesta non esiste.

## Che cosa ha pubblicato OpenAI?

OpenAI ha pubblicato una grande costruzione matematica formalizzata nel proof assistant Lean. Alla fine di questa costruzione compaiono due theorem che intendono stabilire le alternative Clay (C) e (D).

In un articolo matematico tradizionale sono esseri umani esperti a leggere la dimostrazione e a controllare ogni passaggio. Una **dimostrazione formale** aggiunge un secondo livello: la prova viene tradotta in un linguaggio così preciso che ogni dipendenza logica può essere controllata da un piccolo verificatore.

Quel verificatore è il **kernel di Lean**.

Un modo intuitivo per pensarci è questo:

```text
articolo tradizionale
    un matematico legge e controlla gli argomenti

dimostrazione formale Lean
    il matematico scrive la dimostrazione
                ↓
    Lean la trasforma in un oggetto di prova preciso
                ↓
    il kernel controlla ogni dipendenza logica
```

Se manca un passaggio necessario, il theorem finale non può essere costruito — a meno che il file non introduca esplicitamente un'assunzione o un placeholder come `sorry`. Per questo l'audit non si limita a vedere se `lake build` termina bene: controlla anche gli assiomi effettivamente usati dai theorem finali e dove si trovano i `sorry` intenzionali.

## Che cosa può garantire davvero Lean?

Supponiamo che Lean accetti una dimostrazione del theorem formale `X`.

Allora, entro la piccola base fidata del kernel e gli assiomi dichiarati, Lean fornisce una garanzia molto forte che l'oggetto di prova dimostri davvero **X**.

Ma rimane una domanda diversa:

> **X è davvero la traduzione corretta del problema scritto nel PDF ufficiale del Clay?**

Un proof assistant non può rispondere leggendo da solo la prosa matematica del documento originale. Qualcuno deve tradurre quello statement in definizioni formali.

Questa è la distinzione fondamentale dell'intero repository.

Perciò l'audit separa **tre controlli diversi**:

```text
A. OpenAI ha davvero costruito una prova accettata dal kernel?

B. Il theorem provato da OpenAI è esattamente quello richiesto dalla Challenge Comparator?

C. Lo statement Comparator implica davvero una formalizzazione indipendente dello statement Clay?
```

Solo dopo aver verificato tutti e tre gli anelli viene costruito il theorem end-to-end finale.

## La catena completa, spiegata senza gergo

Puoi leggere l'audit come una catena di custodia dell'affermazione matematica:

```text
1. costruzione matematica OpenAI
              ↓
2. theorem finali Lean
              ↓
3. il Comparator ufficiale controlla lo statement richiesto
              ↓
4. kernel Lean + checker indipendente nanoda accettano la prova
              ↓
5. Gap.lean indipendente prova Comparator → ClaySpec
              ↓
6. Adapter.lean compone tutto in ClayOptionC e ClayOptionD
```

Il punto importante non è semplicemente che questi file “funzionano”. L'ultimo file contiene veri theorem Lean del tipo:

```lean
SemanticGapAdapter.openAI_to_ClayOptionC : ClaySpec.ClayOptionC
SemanticGapAdapter.openAI_to_ClayOptionD : ClaySpec.ClayOptionD
```

Quando `Adapter.lean` viene accettato, Lean sta controllando la **composizione dell'intera catena causale formale**. Se un theorem precedente ha il tipo sbagliato, se il ponte semantico va nella direzione logica sbagliata o se manca una premessa necessaria, il termine finale non passa il type-checking.

## Perché esiste una `ClaySpec.lean` indipendente?

Ci sarebbe un problema di circolarità se chiedessimo semplicemente al codice OpenAI di dirci che cosa significa lo statement Clay.

Per questo l'audit contiene una specifica separata di circa 228 righe, `ClaySpec.lean`, scritta a partire dallo statement ufficiale Fefferman/Clay. Importa solo Mathlib ed è stata concettualmente congelata prima del confronto con le definizioni Comparator.

Poi `Gap.lean` deve dimostrare formalmente che la formulazione Comparator è abbastanza forte da implicare quella Clay indipendente.

È qui che vengono controllate differenze matematiche che, a occhio, potrebbero sembrare innocue: derivate coordinate contro derivate di Fréchet, divergenza come somma di derivate contro traccia del Jacobiano, termine convettivo, Laplaciano, gradiente della pressione, condizioni di decadimento, periodicità ed energia.

## Che cosa non può essere delegato completamente a una macchina?

Rimane inevitabilmente una frontiera umana:

```text
PDF ufficiale di Fefferman
            ↓
       ClaySpec.lean
```

Il kernel può controllare tutto **dopo** che lo statement formale è stato scritto. Non può decidere se un essere umano ha tradotto male una frase del PDF.

Per questo l'audit rende questa frontiera piccola e dichiara esplicitamente le scelte interpretative. Un revisore scettico può concentrarsi sulle circa 228 righe di `ClaySpec.lean`, invece di dover rileggere tutta l'enorme costruzione OpenAI.

## Che cosa significa “PASS” — e che cosa non significa

In questo repository **PASS** significa che, alle versioni esatte fissate dall'audit:

- la catena di prova OpenAI compila;
- i theorem sottoposti sono accettati dal Comparator ufficiale;
- il kernel standard di Lean li accetta;
- nanoda accetta indipendentemente la prova esportata;
- il bridge indipendente Comparator→Clay compila;
- i theorem finali OpenAI→`ClayOptionC` / `ClayOptionD` compilano usando soltanto gli assiomi consentiti riportati.

Non significa che il Clay Mathematics Institute abbia ufficialmente accettato il risultato, concluso il proprio processo di revisione o assegnato il Millennium Prize.

Se non sei un programmatore, questa è la cosa principale da ricordare: **la catena formale verificata dalla macchina può essere riprodotta indipendentemente; l'ultimo collegamento fra il testo matematico originale e la sua specifica formale continua a meritare revisione matematica umana.**

## Che cosa viene verificato?

```text
costruzione matematica OpenAI
            ↓
       theorem Lean
            ↓
     ComparatorSolution
            ↓
 Comparator ufficiale + kernel Lean + nanoda
            ↓
  statement Comparator esatto
            ↓
    Gap.lean indipendente
            ↓
  ClaySpec.lean indipendente
            ↓
      alternative Clay (C) e (D)
```

L'idea fondamentale è separare due domande: **la prova è corretta?** e **lo statement dimostrato corrisponde davvero a quello Clay?**

Il kernel Lean può garantire che un termine di prova dimostri esattamente il theorem formalizzato. Da solo, però, non può sapere se quel theorem è la giusta trascrizione di un testo matematico in PDF. Per questo l'audit contiene una `ClaySpec.lean` scritta indipendentemente e un piccolo ponte formale, `Gap.lean`.


## Un secondo audit ha cercato di falsificare il PASS

Dopo il primo audit è stato eseguito un secondo controllo **avversariale**, con l'obiettivo esplicito di trovare un motivo per cui il PASS potesse essere sbagliato.

Il red-team ha effettivamente trovato alcuni problemi di documentazione/provenance degli strumenti. Sono stati corretti. La verifica critica è stata quindi ripetuta usando strumenti identificati esplicitamente e **nanoda ha accettato la soluzione, il kernel Lean l'ha accettata, Comparator ha terminato con successo e il verdetto finale del red-team è rimasto `PASS`**.

Questo è importante perché il secondo controllo non era costruito semplicemente per confermare la conclusione precedente. I dettagli, le trust boundary residue e le note di provenance sono in [`FINAL_RED_TEAM_AUDIT.md`](FINAL_RED_TEAM_AUDIT.md).

## Scegli il livello di verifica

### 5 minuti — controlla le evidenze registrate

È un **controllo rapido delle evidenze**, non una nuova riproduzione completa.

1. Apri `NAVIER_STOKES_AUDIT.md`.
2. Controlla il transcript Comparator:

```bash
grep -E "nanoda kernel accepts|Lean default kernel accepts|Your solution is okay|Finished with result" \
  audit-artifacts/logs/comparator-systemd.log
cat audit-artifacts/logs/lake-build-global.exit
```

Le righe decisive attese sono:

```text
Build completed successfully (9342 jobs).
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running Lean default kernel on solution.
Lean default kernel accepts the solution
Your solution is okay!
Finished with result: success
Main processes terminated with: code=exited/status=0
```

Anche il build globale del repository si è concluso con:

```text
Build completed successfully (11251 jobs).
exit code: 0
```

### 30 minuti — ricompila la catena semantica indipendente

Clona accanto a questo repository il commit OpenAI esatto e compila i tre piccoli file dell'audit:

```bash
git clone https://github.com/openai/NavierStokesAndEuler.git audit-openai
git -C audit-openai checkout 8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538
(cd audit-openai && lake exe cache get)

(cd audit-openai && lake env /bin/bash --noprofile --norc -c '
  set -e
  cd ../semantic-gap-audit
  export LEAN_PATH=.:${LEAN_PATH:-}
  lean -o ClaySpec.olean ClaySpec.lean
  lean -o Gap.olean Gap.lean
  lean -o Adapter.olean Adapter.lean
')
```

Se i comandi terminano senza errori, il tuo kernel Lean ha ricontrollato la specifica indipendente, il ponte Comparator→Clay e la composizione finale OpenAI→Clay.

### Verifica completa — riproduci tutta la catena

Per il massimo livello di indipendenza:

1. clona il commit OpenAI pinned;
2. recupera la cache Mathlib pinned;
3. esegui il `lake build` completo;
4. esegui il Comparator ufficiale con `ComparatorChallenges/NavierStokes.json`;
5. verifica l'export con nanoda e con il kernel Lean;
6. compila `ClaySpec.lean`, `Gap.lean` e `Adapter.lean`.

Le evidenze e la provenance registrate sono in `NAVIER_STOKES_AUDIT.md` e `audit-artifacts/logs/`.

## Perché Lean dà una garanzia forte?

Lean non accetta un theorem perché “sembra convincente”. Un piccolo programma fidato, il **kernel**, controlla l'oggetto di prova rispetto al tipo formale esatto del theorem.

Attenzione però: Lean può compilare un file che contiene `sorry`. Quindi **“`lake build` è riuscito” non basta da solo**.

Questo audit controlla anche:

- la chiusura assiomatica dei theorem finali con `#print axioms`;
- che i `sorry` rilevati siano soltanto i buchi intenzionali della Comparator Challenge;
- che `ComparatorSolution` derivi i theorem richiesti dalla costruzione OpenAI e non dai buchi della Challenge;
- che il Comparator ufficiale accetti la submission;
- che nanoda accetti indipendentemente la prova esportata.

Per i theorem finali l'insieme di assiomi riportato è esattamente:

```text
[propext, Classical.choice, Quot.sound]
```

## Perché serve il Comparator

Il Comparator separa la **Challenge** dalla **Solution**. La configurazione pinned seleziona esattamente:

```text
NavierStokes.Comparator.navier_stokes_breakdown_R3
NavierStokes.Comparator.navier_stokes_breakdown_periodic
```

usa `NavierStokes.ComparatorSolution`, abilita nanoda e ammette soltanto i tre assiomi sopra.

Questo impedisce alla soluzione di cambiare silenziosamente il theorem che deve dimostrare.

## Perché serve anche nanoda

La stessa prova esportata viene controllata da due implementazioni:

```text
proof export ──→ Lean kernel ──→ accepted
            └──→ nanoda      ──→ accepted
```

Non rende impossibile ogni bug, ma riduce la dipendenza da un singolo checker.

## La domanda decisiva: il theorem Comparator è davvero quello Clay?

È la parte che il semplice build non può risolvere.

`semantic-gap-audit/ClaySpec.lean` è stata scritta dal testo ufficiale Fefferman/Clay e importa solo Mathlib. Non importa la prova OpenAI.

Poi `semantic-gap-audit/Gap.lean` importa soltanto:

```lean
import ClaySpec
import NavierStokes.ComparatorDefinitions
```

e dimostra le corrispondenze non letterali tra le due formulazioni: derivate coordinate e derivate di Fréchet, divergenza, convezione, Laplaciano, gradiente della pressione, derivata temporale, decadimento, periodicità ed energia.

Per un risultato di **non-esistenza** la direzione logica fondamentale è:

```text
dati ammessi dal Comparator  →  dati ammessi da Clay
soluzione Clay               →  soluzione Comparator
```

Quindi, se il theorem Comparator dimostra che non esiste una soluzione Comparator, non può esistere neppure una soluzione Clay.

I theorem finali del ponte sono:

```lean
SemanticGap.ComparatorOptionC_to_ClayOptionC :
  ComparatorOptionC → ClayOptionC

SemanticGap.ComparatorOptionD_to_ClayOptionD :
  ComparatorOptionD → ClayOptionD

SemanticGapAdapter.openAI_to_ClayOptionC : ClaySpec.ClayOptionC
SemanticGapAdapter.openAI_to_ClayOptionD : ClaySpec.ClayOptionD
```

## Che cosa resta affidato al giudizio umano?

Rimane una frontiera inevitabile:

```text
testo matematico di Fefferman  →  ClaySpec.lean
```

L'audit mantiene questa superficie piccola: `ClaySpec.lean` è di 228 righe. Le principali scelte interpretative dichiarate sono:

- `C∞` su `ℝ³ × [0,∞)` è rappresentato da `ContDiffOn ℝ ∞` sul semispazio chiuso;
- un multiindice è rappresentato da una parola finita di direzioni coordinate;
- i valori assoluti vettoriali nelle condizioni di decadimento sono rappresentati dalla norma euclidea.

Il confronto clausola per clausola è in `semantic-gap-audit/CLAUSE_COMPARISON.md`.

## Che cosa significa il PASS

Il PASS tecnico significa:

> Al commit OpenAI pinned, i theorem accettati da Lean, dal Comparator ufficiale e da nanoda implicano le alternative (C) e (D) di una specifica Lean indipendente del relativo statement Fefferman/Clay, entro le trust boundary umane dichiarate esplicitamente.

Non significa che il Clay Mathematics Institute abbia ufficialmente accettato il risultato o assegnato il Millennium Prize.

## Da quali file iniziare

Se non conosci Lean, leggi nell'ordine:

1. `NAVIER_STOKES_AUDIT.md` — evidenze e verdetto;
2. `semantic-gap-audit/CLAUSE_COMPARISON.md` — confronto comprensibile degli statement;
3. `semantic-gap-audit/ClaySpec.lean` — trascrizione Clay indipendente;
4. `semantic-gap-audit/Gap.lean` — ponte semantico formale;
5. `audit-artifacts/logs/comparator-systemd.log` — run riuscito di Comparator/kernel/nanoda.

## Baseline pinned

```text
OpenAI commit: 8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538
Lean:          v4.34.0-rc2
Lean commit:   6a10ac8c22beadecabdbb0919c2b50214762f91d
Mathlib:       85e3a25e006c35636f0e53b0e9296caca2685bc0
Comparator:    19e111e2141cf333c7daff0f64c5f24acc91dd2e
```

L'audit è legato intenzionalmente a queste revisioni esatte. Non sostituirle silenziosamente con una versione successiva di `main`.

---

## Glossario per chi parte da zero

- **Theorem / teorema** — un'affermazione matematica accompagnata da una dimostrazione.
- **Lean** — un proof assistant: software per scrivere matematica in un linguaggio abbastanza preciso da poter essere controllato da una macchina.
- **Kernel** — la piccola parte fidata di Lean che controlla se un oggetto di prova ha davvero il tipo del theorem dichiarato.
- **Compilare / build** — in questo contesto significa chiedere a Lean di elaborare e controllare i file formali. Per i theorem finali si controllano anche gli assiomi, perché un file con `sorry` può comunque essere compilato.
- **`sorry`** — un placeholder esplicito per una prova mancante. È utile durante lo sviluppo, ma non deve costituire una dipendenza nascosta di un theorem finale auditato.
- **Assioma** — un'ipotesi che la dimostrazione può usare senza dimostrarla all'interno del progetto.
- **Comparator** — un sistema esterno che controlla che la Solution dimostri esattamente il theorem della Challenge e usi solo gli assiomi consentiti.
- **nanoda** — un checker separato che ricontrolla la prova Lean esportata indipendentemente dall'implementazione standard del kernel Lean.
- **Commit** — una fotografia esatta di un repository Git. Fissare il commit impedisce che l'audit cambi silenziosamente quando il repository viene aggiornato.
- **Hash SHA-256** — una sorta di impronta digitale di un file: se cambia anche un solo byte, quasi certamente cambia anche l'impronta.
- **`ClaySpec.lean`** — la trascrizione formale indipendente dello statement Clay/Fefferman usata dall'audit.
- **`Gap.lean`** — la prova formale che lo statement Comparator implica la specifica Clay indipendente.
- **`Adapter.lean`** — il file finale che compone i theorem OpenAI con il ponte semantico indipendente.

## Licenza e citazione

Il codice Lean/sorgente originale creato specificamente per questo audit è
rilasciato sotto [Apache License 2.0](LICENSES/Apache-2.0.txt). La documentazione,
i report e le traduzioni originali dell'audit sono rilasciati sotto
[Creative Commons Attribution 4.0 International](LICENSES/CC-BY-4.0.txt)
(CC BY 4.0).

Riuso, modifica, ridistribuzione e uso commerciale sono consentiti secondo la
licenza applicabile; l'attribuzione è obbligatoria. Se usi, discuti, adatti o ti
basi materialmente su questo audit, sulla sua formalizzazione o sui suoi
risultati in un lavoro accademico o tecnico, cita la repository usando
[CITATION.cff](CITATION.cff). La citazione dell'audit non sostituisce la corretta
citazione o attribuzione del lavoro OpenAI upstream o di altre fonti terze.

> Francesco Antonio De Luca (2026). “Independent Verification of OpenAI's
> Navier–Stokes Formal Proof.” Version 1.0.1. GitHub repository.
> <https://github.com/francescoantoniodeluca/navier-stokes-formal-audit>

Il materiale di terzi mantiene copyright e licenze originali. Vedi
[THIRD_PARTY.md](THIRD_PARTY.md) e [LICENSE.md](LICENSE.md).
