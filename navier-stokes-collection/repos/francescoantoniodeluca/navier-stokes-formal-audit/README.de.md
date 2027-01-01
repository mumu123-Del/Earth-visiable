[English](README.md) · [Français](README.fr.md) · [Italiano](README.it.md) · [中文](README.zh-CN.md) · [العربية](README.ar.md) · [Русский](README.ru.md) · [Deutsch](README.de.md) · [Español](README.es.md) · [한국어](README.ko.md) · [日本語](README.ja.md) · [Português](README.pt.md)


<p align="center">
  <a href="https://openai.com/index/navier-stokes-solution/">
    <img src="https://images.ctfassets.net/kftzwdyauwt9/75EbpsuBOy5LbUgCppWXD1/88da8c19dcf76d6f4f8fd7485dcb6346/navier-stokes-light-master.png?w=1920&q=80&fm=webp" alt="OpenAI Navier–Stokes vortex visualization" width="920">
  </a>
</p>

<p align="center"><em>OpenAI-Visualisierung des in der Navier–Stokes-Ankündigung beschriebenen Wirbelmechanismus. <a href="https://openai.com/index/navier-stokes-solution/">OpenAI source</a>.</em></p>

# Eine Anleitung ohne Programmierkenntnisse zur Überprüfung von OpenAIs formalem Navier–Stokes-Ergebnis

> **Man muss weder programmieren können noch Lean oder fortgeschrittene Strömungsmechanik kennen, um zu verstehen, was hier geprüft wird.** Diese Seite beginnt ganz von vorn und bietet anschließend drei Prüfwege: einen 5-Minuten-Evidenzcheck, eine etwa 30-minütige erneute Maschinenprüfung und eine vollständige Reproduktion.

## Auditierter Upstream-Beweis

- Offizielles Repository: [`openai/NavierStokesAndEuler`](https://github.com/openai/NavierStokesAndEuler)
- Exakt auditierter Commit: [`8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538`](https://github.com/openai/NavierStokesAndEuler/commit/8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538)
- Offizielle OpenAI-Seite: [On the Navier–Stokes Millennium Prize Problem](https://openai.com/index/navier-stokes-solution/)

Dieses Repository ist ein unabhängiges Audit des formalen OpenAI-Beweises am exakt angegebenen Commit. Es ist kein offizielles OpenAI-Repository.


## 🔎 Das Ergebnis schnell überprüfen

Wenn Sie zuerst die stärksten Belege prüfen möchten, beginnen Sie mit diesen Dateien:

| | File |
|---|---|
| **Abschließendes adversariales Audit** | [`FINAL_RED_TEAM_AUDIT.md`](FINAL_RED_TEAM_AUDIT.md) |
| **Vollständiges technisches Audit** | [`NAVIER_STOKES_AUDIT.md`](NAVIER_STOKES_AUDIT.md) |
| **Klauselweiser Vergleich Clay ↔ Comparator** | [`semantic-gap-audit/CLAUSE_COMPARISON.md`](semantic-gap-audit/CLAUSE_COMPARISON.md) |
| **Unabhängige Clay-Spezifikation** | [`semantic-gap-audit/ClaySpec.lean`](semantic-gap-audit/ClaySpec.lean) |
| **Unabhängige semantische Brücke** | [`semantic-gap-audit/Gap.lean`](semantic-gap-audit/Gap.lean) |
| **End-to-End-Komposition OpenAI → Clay** | [`semantic-gap-audit/Adapter.lean`](semantic-gap-audit/Adapter.lean) |
| **Comparator + nanoda + Lean-Kernel-Protokoll** | [`audit-artifacts/logs/comparator-systemd.log`](audit-artifacts/logs/comparator-systemd.log) |
| **Exit-Code des vollständigen Builds** | [`audit-artifacts/logs/lake-build-global.exit`](audit-artifacts/logs/lake-build-global.exit) |


## Ganz von vorn: Worum geht es beim Navier–Stokes-Problem?

Die Navier–Stokes-Gleichungen sind mathematische Gleichungen zur Beschreibung der Bewegung von Flüssigkeiten und Gasen. Stark vereinfacht beschreiben sie, wie sich Größen wie Geschwindigkeit und Druck eines Fluids entwickeln.

Die berühmte offene Frage besteht nicht darin, die Gleichungen aufzuschreiben. Gefragt wird, ob in drei Raumdimensionen hinreichend glatte Anfangsdaten immer zu einer Lösung führen, die für alle zukünftigen Zeiten glatt bleibt, oder ob eine echte Singularität beziehungsweise ein Breakdown auftreten kann.

Dies ist eines der **Millennium-Probleme** des Clay Mathematics Institute. Die offizielle Aufgabenbeschreibung von Charles Fefferman nennt mehrere zulässige Alternativen. Die hier geprüfte OpenAI-Formalisierung zielt auf die beiden Breakdown-Alternativen **(C)** und **(D)**:

- **(C)** betrifft den gesamten Raum `ℝ³` und eine Lösungsklasse mit gleichmäßig beschränkter Energie;
- **(D)** betrifft den periodischen dreidimensionalen Torus `ℝ³/ℤ³`.

„Das Problem lösen“ bedeutet hier also nicht, eine einzelne Fluidsimulation auszurechnen. Es bedeutet, einen allgemeinen mathematischen Satz zu beweisen: Es gibt zulässige glatte Daten, für die die verlangte globale glatte Lösung nicht existiert.

## Was hat OpenAI veröffentlicht?

OpenAI hat eine große mathematische Konstruktion im Beweisassistenten Lean formalisiert. Am Ende stehen zwei Theoreme, die die Clay-Alternativen (C) und (D) beweisen sollen.

Bei einem klassischen mathematischen Artikel prüfen Menschen die Argumente. Eine **formale Beweisführung** fügt eine zweite Ebene hinzu: Jeder logische Schritt wird in eine so präzise Sprache übersetzt, dass ein kleiner Prüfer ihn maschinell kontrollieren kann.

Dieser Prüfer ist der **Lean-Kernel**.

```text
klassischer Artikel
    Menschen prüfen die Argumente

formaler Lean-Beweis
    Mathematiker schreibt den Beweis
              ↓
    Lean erzeugt ein präzises Beweisobjekt
              ↓
    der Kernel prüft jede logische Abhängigkeit
```

Fehlt ein notwendiger Schritt, kann das endgültige Theorem nicht konstruiert werden — außer die Entwicklung verwendet ausdrücklich eine Annahme oder einen Platzhalter wie `sorry`. Deshalb prüft dieses Audit mehr als nur `lake build`: Es untersucht auch die tatsächlich verwendeten Axiome und die absichtlichen `sorry`-Stellen.

## Was garantiert Lean wirklich?

Wenn Lean einen formalen Satz `X` akzeptiert, gibt es — unter Voraussetzung des kleinen vertrauenswürdigen Kernels und der ausdrücklich gemeldeten Axiome — eine sehr starke Garantie, dass das Beweisobjekt tatsächlich **X** beweist.

Davon getrennt ist jedoch die Frage:

> **Ist X wirklich die korrekte Formalisierung des Textes im offiziellen Clay-PDF?**

Diese Frage kann ein Beweisassistent nicht allein durch Lesen natürlicher Sprache beantworten. Deshalb trennt das Audit drei Prüfungen:

```text
A. Hat OpenAI wirklich einen vom Kernel akzeptierten Beweis konstruiert?
B. Ist OpenAIs Theorem exakt das von der Comparator-Challenge verlangte Theorem?
C. Impliziert das Comparator-Theorem wirklich eine unabhängig geschriebene Formalisierung des Clay-Statements?
```

## Die gesamte Kette in Alltagssprache

```text
1. mathematische Konstruktion von OpenAI
              ↓
2. endgültige Lean-Theoreme
              ↓
3. Comparator prüft das exakt verlangte Theorem
              ↓
4. Lean-Kernel + unabhängiger nanoda-Checker akzeptieren den Beweis
              ↓
5. unabhängiges Gap.lean beweist Comparator → ClaySpec
              ↓
6. Adapter.lean setzt alles zu ClayOptionC und ClayOptionD zusammen
```

Der letzte Schritt enthält echte Lean-Theoreme:

```lean
SemanticGapAdapter.openAI_to_ClayOptionC : ClaySpec.ClayOptionC
SemanticGapAdapter.openAI_to_ClayOptionD : ClaySpec.ClayOptionD
```

Wenn `Adapter.lean` akzeptiert wird, prüft Lean die **Komposition der gesamten formalen Kausalkette**. Ein falscher Theoremtyp, eine logisch falsch gerichtete Brücke oder eine fehlende Voraussetzung verhindert das Type-Checking des Endterms.

## Warum gibt es eine unabhängige `ClaySpec.lean`?

Es wäre zirkulär, OpenAIs eigenen Code entscheiden zu lassen, was das Clay-Statement bedeutet. Deshalb enthält das Audit eine separate 228-zeilige `ClaySpec.lean`, die aus dem Fefferman/Clay-Text erstellt wurde und nur Mathlib importiert.

`Gap.lean` muss anschließend formal beweisen, dass die Comparator-Formulierung diese unabhängige Clay-Formulierung impliziert. Dort werden Unterschiede wie Koordinatenableitungen gegenüber Fréchet-Ableitungen, Divergenz, Konvektion, Laplace-Operator, Druckgradient, Abfallbedingungen, Periodizität und Energie mathematisch verbunden.

## Was bleibt menschliche Arbeit?

Eine unvermeidbare Grenze bleibt:

```text
offizielles Fefferman-PDF
          ↓
     ClaySpec.lean
```

Der Kernel kann alles **nach** der Formalisierung prüfen, aber nicht selbst feststellen, ob ein Mensch einen Satz aus dem PDF falsch übersetzt hat. Deshalb hält das Audit diese Oberfläche klein und dokumentiert die Interpretationsentscheidungen ausdrücklich.

## Was bedeutet „PASS“ — und was nicht?

**PASS** bedeutet hier: Bei den exakt festgehaltenen Versionen baut die OpenAI-Beweiskette, Comparator akzeptiert die eingereichten Theoreme, Lean-Kernel und nanoda akzeptieren den Beweis, die unabhängige Comparator→Clay-Brücke kompiliert und die endgültigen OpenAI→`ClayOptionC` / `ClayOptionD`-Theoreme werden nur mit den angegebenen erlaubten Axiomen akzeptiert.

Es bedeutet **nicht**, dass das Clay Mathematics Institute das Resultat offiziell anerkannt, seine eigene Prüfung abgeschlossen oder den Millennium-Preis vergeben hat.

Für Nichtprogrammierer ist der wichtigste Gedanke: **Die maschinengeprüfte formale Kette ist reproduzierbar; die Übersetzung vom mathematischen Originaltext zu `ClaySpec.lean` bleibt eine kleine, ausdrücklich sichtbare menschliche Prüfoberfläche.**

## Was wird überprüft?

```text
mathematische OpenAI-Konstruktion
            ↓
       Lean-Theoreme
            ↓
     ComparatorSolution
            ↓
 offizieller Comparator + Lean-Kernel + nanoda
            ↓
  exaktes Comparator-Statement
            ↓
   unabhängiges Gap.lean
            ↓
 unabhängiges ClaySpec.lean
            ↓
      Clay-Optionen (C) und (D)
```

Entscheidend ist die Trennung zweier Fragen: **Ist der Beweis korrekt?** und **entspricht der bewiesene formale Satz tatsächlich dem Clay-Statement?**

Der Lean-Kernel kann garantieren, dass ein Beweisterm genau den formalisierten Satz beweist. Er kann aber nicht allein entscheiden, ob dieser Satz die richtige Übersetzung eines mathematischen PDF-Textes ist. Deshalb enthält dieses Audit eine unabhängig geschriebene `ClaySpec.lean` und eine kleine formale Brücke `Gap.lean`.

## Wähle die Prüftiefe

### 5 Minuten — aufgezeichnete Evidenz kontrollieren

Dies ist ein **schneller Evidenzcheck**, keine vollständige Neureproduktion.

1. Öffne `NAVIER_STOKES_AUDIT.md`.
2. Prüfe das Comparator-Log:

```bash
grep -E "nanoda kernel accepts|Lean default kernel accepts|Your solution is okay|Finished with result" \
  audit-artifacts/logs/comparator-systemd.log
cat audit-artifacts/logs/lake-build-global.exit
```

Die entscheidenden erwarteten Zeilen sind:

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

Der vollständige Repository-Build endete außerdem mit:

```text
Build completed successfully (11251 jobs).
exit code: 0
```

### 30 Minuten — unabhängige semantische Kette neu kompilieren

Klone den exakten OpenAI-Commit neben dieses Audit-Repository und kompiliere die drei kleinen Audit-Dateien:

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

Wenn diese Befehle erfolgreich sind, hat dein eigener Lean-Kernel die unabhängige Spezifikation, die Comparator→Clay-Brücke und die abschließende OpenAI→Clay-Komposition erneut geprüft.

### Vollständige Verifikation — gesamte Kette reproduzieren

Für maximale Unabhängigkeit: exakten OpenAI-Commit klonen, gepinnten Mathlib-Cache laden, vollständiges `lake build` ausführen, den offiziellen Comparator mit `ComparatorChallenges/NavierStokes.json` starten, den Export mit nanoda und Lean prüfen und anschließend `ClaySpec.lean`, `Gap.lean` und `Adapter.lean` kompilieren.

Die aufgezeichnete Evidenz und Provenienz stehen in `NAVIER_STOKES_AUDIT.md` und `audit-artifacts/logs/`.

## Warum liefert Lean eine starke Garantie?

Lean akzeptiert einen Satz nicht, weil er „überzeugend aussieht“. Ein kleiner vertrauenswürdiger **Kernel** prüft das Beweisobjekt gegen den exakten formalen Typ des Satzes.

Wichtig: Lean kann Dateien mit `sorry` kompilieren. Daher reicht **„`lake build` war erfolgreich“ allein nicht aus**.

Dieses Audit prüft zusätzlich die Axiomabhängigkeiten mit `#print axioms`, die Herkunft aller `sorry`, die Ableitung der `ComparatorSolution` aus der OpenAI-Konstruktion, die Annahme durch den offiziellen Comparator und die unabhängige Prüfung durch nanoda.

Für die finalen Sätze werden genau diese Axiome gemeldet:

```text
[propext, Classical.choice, Quot.sound]
```

## Warum ist Comparator wichtig?

Comparator trennt **Challenge** und **Solution**. Die gepinnte Konfiguration wählt genau die beiden Navier–Stokes-Sätze aus, verwendet `NavierStokes.ComparatorSolution`, aktiviert nanoda und erlaubt nur die drei genannten Axiome. Dadurch kann die Lösung den zu beweisenden Satz nicht unbemerkt verändern.

## Warum nanoda?

Der gleiche exportierte Beweis wird von zwei Implementierungen geprüft:

```text
proof export ──→ Lean kernel ──→ accepted
            └──→ nanoda      ──→ accepted
```

## Die entscheidende Frage: Ist der Comparator-Satz wirklich der Clay-Satz?

`semantic-gap-audit/ClaySpec.lean` wurde aus dem offiziellen Fefferman/Clay-Text erstellt und importiert nur Mathlib. OpenAIs Beweis wird nicht importiert.

`semantic-gap-audit/Gap.lean` importiert direkt nur:

```lean
import ClaySpec
import NavierStokes.ComparatorDefinitions
```

und beweist die nicht wörtlichen Entsprechungen zwischen beiden Formulierungen: Koordinaten- und Fréchet-Ableitungen, Divergenz, Konvektion, Laplace-Operator, Druckgradient, Zeitableitung, Abfall, Periodizität und Energie.

Für eine **Nichtexistenzaussage** ist die Richtung entscheidend:

```text
Comparator-zulässige Daten  →  Clay-zulässige Daten
Clay-Lösung                 →  Comparator-Lösung
```

Die finalen Brückensätze sind:

```lean
SemanticGap.ComparatorOptionC_to_ClayOptionC :
  ComparatorOptionC → ClayOptionC

SemanticGap.ComparatorOptionD_to_ClayOptionD :
  ComparatorOptionD → ClayOptionD

SemanticGapAdapter.openAI_to_ClayOptionC : ClaySpec.ClayOptionC
SemanticGapAdapter.openAI_to_ClayOptionD : ClaySpec.ClayOptionD
```

## Was bleibt menschliche Beurteilung?

Eine unvermeidbare Grenze bleibt:

```text
Feffermans mathematischer Text  →  ClaySpec.lean
```

Das Audit hält diese Fläche klein: `ClaySpec.lean` umfasst 228 Zeilen. Die Interpretationsentscheidungen sind in `semantic-gap-audit/CLAUSE_COMPARISON.md` dokumentiert.

## Was bedeutet PASS?

PASS bedeutet technisch, dass am gepinnten OpenAI-Commit die von Lean, dem offiziellen Comparator und nanoda akzeptierten Sätze die Optionen (C) und (D) einer unabhängig geschriebenen Lean-Spezifikation des relevanten Fefferman/Clay-Statements implizieren, vorbehaltlich der dokumentierten menschlichen Interpretationsgrenzen.

Es bedeutet nicht, dass das Clay Mathematics Institute das Ergebnis offiziell anerkannt oder den Millennium Prize vergeben hat.

## Zuerst lesen

1. `NAVIER_STOKES_AUDIT.md`
2. `semantic-gap-audit/CLAUSE_COMPARISON.md`
3. `semantic-gap-audit/ClaySpec.lean`
4. `semantic-gap-audit/Gap.lean`
5. `audit-artifacts/logs/comparator-systemd.log`

## Gepinnte Baseline

```text
OpenAI commit: 8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538
Lean:          v4.34.0-rc2
Lean commit:   6a10ac8c22beadecabdbb0919c2b50214762f91d
Mathlib:       85e3a25e006c35636f0e53b0e9296caca2685bc0
Comparator:    19e111e2141cf333c7daff0f64c5f24acc91dd2e
```

---

## Glossar für Einsteiger

- **Theorem** — mathematische Aussage mit Beweis.
- **Lean** — Beweisassistent, mit dem Mathematik in maschinenprüfbarer Form geschrieben wird.
- **Kernel** — kleiner vertrauenswürdiger Teil von Lean, der Beweisobjekte prüft.
- **Build / Kompilieren** — Lean verarbeitet und prüft die formalen Dateien. Ein `sorry` kann trotzdem einen Build erlauben; daher werden zusätzlich die Axiome geprüft.
- **`sorry`** — expliziter Platzhalter für einen noch fehlenden Beweis.
- **Axiom** — Annahme, die innerhalb der Entwicklung nicht erneut bewiesen wird.
- **Comparator** — externes System, das Challenge und Solution sowie die erlaubten Axiome vergleicht.
- **nanoda** — separater Prüfer für den exportierten Lean-Beweis.
- **Commit** — exakter Snapshot eines Git-Repositories.
- **SHA-256-Hash** — digitaler Fingerabdruck einer Datei.
- **`ClaySpec.lean`** — unabhängige formale Übertragung des Clay/Fefferman-Statements.
- **`Gap.lean`** — formaler Beweis Comparator → unabhängige Clay-Spezifikation.
- **`Adapter.lean`** — endgültige Komposition mit OpenAIs Theoremen.

## Ein zweites Audit versuchte, den PASS zu widerlegen

Nach dem ersten Audit wurde eine zweite **adversariale Red-Team-Prüfung** mit dem ausdrücklichen Ziel durchgeführt, einen Grund zu finden, warum der PASS falsch sein könnte.

Dabei wurden tatsächlich Dokumentations-/Provenienzprobleme bei Werkzeugen gefunden und korrigiert. Die kritische Prüfung wurde anschließend mit eindeutig identifizierten Werkzeugen wiederholt: **nanoda akzeptierte die Lösung, der Lean-Kernel akzeptierte sie, Comparator meldete Erfolg und das endgültige Red-Team-Urteil blieb `PASS`**.

Details, verbleibende Vertrauensgrenzen und Provenienzangaben stehen in [`FINAL_RED_TEAM_AUDIT.md`](FINAL_RED_TEAM_AUDIT.md).

## Lizenz und Zitation

Originaler Lean-/Quellcode, der eigens für dieses Audit erstellt wurde, steht
unter der [Apache License 2.0](LICENSES/Apache-2.0.txt). Originale Berichte,
Dokumentation und Übersetzungen des Audits stehen unter
[Creative Commons Attribution 4.0 International](LICENSES/CC-BY-4.0.txt)
(CC BY 4.0).

Wiederverwendung, Änderung, Weitergabe und kommerzielle Nutzung sind nach der
jeweils geltenden Lizenz erlaubt; Namensnennung ist erforderlich. Wenn eine
akademische oder technische Arbeit dieses Audit, seine Formalisierung oder
seine Ergebnisse nutzt, erörtert, anpasst oder wesentlich darauf aufbaut,
zitieren Sie bitte dieses Repository anhand von [CITATION.cff](CITATION.cff).
Die Zitation des Audits ersetzt nicht die angemessene Zitation oder
Namensnennung der vorgelagerten OpenAI-Arbeit oder anderer Quellen Dritter.

> Francesco Antonio De Luca (2026). “Independent Verification of OpenAI's
> Navier–Stokes Formal Proof.” Version 1.0.1. GitHub repository.
> <https://github.com/francescoantoniodeluca/navier-stokes-formal-audit>

Materialien Dritter behalten ihre ursprünglichen Rechte und Lizenzbedingungen.
Siehe [THIRD_PARTY.md](THIRD_PARTY.md) und [LICENSE.md](LICENSE.md).
