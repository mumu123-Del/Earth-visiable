[English](README.md) · [Français](README.fr.md) · [Italiano](README.it.md) · [中文](README.zh-CN.md) · [العربية](README.ar.md) · [Русский](README.ru.md) · [Deutsch](README.de.md) · [Español](README.es.md) · [한국어](README.ko.md) · [日本語](README.ja.md) · [Português](README.pt.md)


<p align="center">
  <a href="https://openai.com/index/navier-stokes-solution/">
    <img src="https://images.ctfassets.net/kftzwdyauwt9/75EbpsuBOy5LbUgCppWXD1/88da8c19dcf76d6f4f8fd7485dcb6346/navier-stokes-light-master.png?w=1920&q=80&fm=webp" alt="OpenAI Navier–Stokes vortex visualization" width="920">
  </a>
</p>

<p align="center"><em>Visualisation OpenAI du mécanisme tourbillonnaire présenté dans son annonce Navier–Stokes. <a href="https://openai.com/index/navier-stokes-solution/">OpenAI source</a>.</em></p>

# Guide sans programmation pour vérifier le résultat formel Navier–Stokes d’OpenAI

> **Il n'est pas nécessaire de connaître la programmation, Lean ou la mécanique des fluides avancée pour comprendre ce qui est vérifié ici.** Cette page part de zéro, puis propose trois niveaux de vérification : un contrôle des preuves enregistrées en 5 minutes, une nouvelle vérification par la machine en environ 30 minutes, et une reproduction complète.

## Preuve upstream auditée

- Dépôt officiel : [`openai/NavierStokesAndEuler`](https://github.com/openai/NavierStokesAndEuler)
- Commit exact audité : [`8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538`](https://github.com/openai/NavierStokesAndEuler/commit/8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538)
- Page officielle OpenAI : [On the Navier–Stokes Millennium Prize Problem](https://openai.com/index/navier-stokes-solution/)

Ce dépôt est un audit indépendant de la preuve formelle d’OpenAI au commit exact ci-dessus. Ce n’est pas un dépôt officiel d’OpenAI.


## 🔎 Vérifier rapidement le résultat

Pour examiner d'abord les preuves les plus importantes, commencez par ces fichiers :

| | File |
|---|---|
| **Audit contradictoire final** | [`FINAL_RED_TEAM_AUDIT.md`](FINAL_RED_TEAM_AUDIT.md) |
| **Audit technique complet** | [`NAVIER_STOKES_AUDIT.md`](NAVIER_STOKES_AUDIT.md) |
| **Comparaison clause par clause Clay ↔ Comparator** | [`semantic-gap-audit/CLAUSE_COMPARISON.md`](semantic-gap-audit/CLAUSE_COMPARISON.md) |
| **Spécification Clay indépendante** | [`semantic-gap-audit/ClaySpec.lean`](semantic-gap-audit/ClaySpec.lean) |
| **Pont sémantique indépendant** | [`semantic-gap-audit/Gap.lean`](semantic-gap-audit/Gap.lean) |
| **Composition de bout en bout OpenAI → Clay** | [`semantic-gap-audit/Adapter.lean`](semantic-gap-audit/Adapter.lean) |
| **Journal Comparator + nanoda + noyau Lean** | [`audit-artifacts/logs/comparator-systemd.log`](audit-artifacts/logs/comparator-systemd.log) |
| **Code de sortie du build global** | [`audit-artifacts/logs/lake-build-global.exit`](audit-artifacts/logs/lake-build-global.exit) |


## Commençons au début : quel est le problème de Navier–Stokes ?

Les équations de Navier–Stokes sont des équations mathématiques qui décrivent le mouvement des fluides. Très grossièrement, elles indiquent comment des grandeurs telles que la vitesse et la pression évoluent lorsqu'un fluide se déplace.

La difficulté célèbre n'est pas d'écrire ces équations. La question est de savoir si, en trois dimensions spatiales, des données initiales suffisamment régulières donnent toujours une solution qui reste régulière pour tout temps futur, ou si une véritable singularité — un « breakdown » — peut se produire.

Il s'agit de l'un des **problèmes du prix du millénaire** du Clay Mathematics Institute. L'énoncé officiel de Charles Fefferman présente plusieurs alternatives admissibles. Le développement formel d'OpenAI étudié ici vise les deux alternatives de **breakdown**, appelées traditionnellement **(C)** et **(D)** :

- **(C)** concerne l'espace entier `ℝ³` et une classe de solutions à énergie uniformément bornée ;
- **(D)** concerne le cas périodique, le tore tridimensionnel `ℝ³/ℤ³`.

Ainsi, « résoudre le problème » ne signifie pas calculer une simulation particulière. Il s'agit de démontrer un énoncé mathématique général : il existe des données lisses admissibles pour lesquelles la solution globale lisse exigée n'existe pas.

## Qu'a publié OpenAI ?

OpenAI a publié un vaste développement mathématique formalisé dans l'assistant de preuve Lean. À la fin de ce développement se trouvent deux théorèmes destinés à établir les alternatives Clay (C) et (D).

Dans un article mathématique classique, des experts humains lisent la preuve. Une **preuve formelle** ajoute une seconde couche : les arguments sont traduits dans un langage si précis qu'un petit vérificateur peut contrôler chaque dépendance logique.

Ce vérificateur est le **noyau de Lean**.

```text
article traditionnel
    des humains contrôlent les arguments

preuve formelle Lean
    le mathématicien écrit la preuve
              ↓
    Lean construit un objet de preuve précis
              ↓
    le noyau vérifie chaque dépendance logique
```

Si une étape indispensable manque, le théorème final ne peut pas être construit — sauf si le développement introduit explicitement une hypothèse ou un trou comme `sorry`. C'est pourquoi cet audit ne se contente pas de lancer `lake build` : il inspecte aussi les axiomes des théorèmes finaux et l'emplacement des `sorry` intentionnels.

## Que garantit réellement Lean ?

Si Lean accepte une preuve d'un énoncé formel `X`, alors, sous réserve du petit noyau de confiance et des axiomes explicitement déclarés, nous avons une garantie très forte que la preuve établit bien **X**.

Mais une autre question subsiste :

> **X est-il vraiment la bonne traduction de l'énoncé écrit dans le PDF officiel du Clay ?**

Un assistant de preuve ne peut pas le décider en lisant seul un texte mathématique en langage naturel. Un humain doit formaliser cet énoncé.

L'audit sépare donc **trois contrôles** :

```text
A. OpenAI a-t-il réellement construit une preuve acceptée par le noyau ?
B. Le théorème OpenAI est-il exactement celui exigé par la Challenge Comparator ?
C. L'énoncé Comparator implique-t-il réellement une formalisation indépendante de l'énoncé Clay ?
```

## La chaîne complète, en langage courant

```text
1. construction mathématique OpenAI
              ↓
2. théorèmes Lean finaux
              ↓
3. Comparator vérifie le théorème exact demandé
              ↓
4. noyau Lean + vérificateur indépendant nanoda acceptent la preuve
              ↓
5. Gap.lean indépendant prouve Comparator → ClaySpec
              ↓
6. Adapter.lean compose tout en ClayOptionC et ClayOptionD
```

Le dernier fichier contient réellement les théorèmes Lean :

```lean
SemanticGapAdapter.openAI_to_ClayOptionC : ClaySpec.ClayOptionC
SemanticGapAdapter.openAI_to_ClayOptionD : ClaySpec.ClayOptionD
```

Lorsque `Adapter.lean` est accepté, Lean vérifie la **composition de toute la chaîne formelle**. Si un théorème antérieur a le mauvais type, si le pont sémantique va dans le mauvais sens logique ou si une hypothèse manque, le terme final ne passe pas le contrôle de types.

## Pourquoi une `ClaySpec.lean` indépendante ?

Il serait circulaire de demander au code OpenAI lui-même ce que signifie l'énoncé Clay. L'audit contient donc une spécification indépendante de 228 lignes, `ClaySpec.lean`, écrite à partir de l'énoncé Fefferman/Clay et n'important que Mathlib.

Ensuite `Gap.lean` doit démontrer formellement que la formulation Comparator est assez forte pour impliquer cette formulation Clay indépendante. C'est là que sont vérifiées les différences de notation : dérivées coordonnées et dérivées de Fréchet, divergence, convection, Laplacien, gradient de pression, décroissance, périodicité et énergie.

## Ce qu'une machine ne peut pas éliminer complètement

Une frontière humaine reste inévitable :

```text
PDF officiel Fefferman
          ↓
     ClaySpec.lean
```

Le noyau vérifie tout ce qui vient **après** l'écriture de l'énoncé formel. Il ne peut pas détecter à lui seul une mauvaise traduction d'une phrase du PDF. L'audit garde donc cette surface petite et documente explicitement les choix d'interprétation.

## Ce que signifie « PASS » — et ce que cela ne signifie pas

Ici, **PASS** signifie qu'aux versions exactes figées par l'audit, la chaîne OpenAI construit, les théorèmes soumis sont acceptés par Comparator, le noyau Lean et nanoda, le pont indépendant Comparator→Clay compile, et les théorèmes finaux OpenAI→`ClayOptionC` / `ClayOptionD` sont acceptés avec uniquement les axiomes autorisés déclarés.

Cela ne signifie pas que le Clay Mathematics Institute a officiellement accepté le résultat, achevé sa propre évaluation ou attribué le prix du millénaire.

Pour un lecteur non programmeur, l'idée essentielle est donc : **la chaîne formelle peut être reproduite par la machine ; la traduction finale du texte mathématique humain vers `ClaySpec.lean` reste une petite surface qui mérite une revue mathématique humaine indépendante.**

## Que vérifie-t-on ?

```text
construction mathématique OpenAI
            ↓
      théorèmes Lean
            ↓
     ComparatorSolution
            ↓
 Comparator officiel + noyau Lean + nanoda
            ↓
  énoncé Comparator exact
            ↓
     Gap.lean indépendant
            ↓
   ClaySpec.lean indépendant
            ↓
      options Clay (C) et (D)
```

L’idée essentielle est de séparer deux questions : **la preuve est-elle correcte ?** et **l’énoncé démontré correspond-il réellement à l’énoncé de Clay ?**

Le noyau Lean peut garantir qu’un terme de preuve démontre exactement le théorème formalisé. En revanche, il ne peut pas déterminer à lui seul si ce théorème est la bonne transcription d’un texte mathématique dans un PDF. C’est pourquoi cet audit contient une `ClaySpec.lean` écrite indépendamment et un petit pont formel, `Gap.lean`.


## Un second audit a tenté de réfuter le PASS

Après le premier audit, une seconde revue **adversariale** a été menée avec pour objectif explicite de trouver une raison pour laquelle le PASS pourrait être erroné.

Elle a effectivement trouvé des problèmes de documentation/provenance des outils. Ils ont été corrigés. La vérification critique a ensuite été répétée avec des outils explicitement identifiés et **nanoda a accepté la solution, le noyau Lean l'a acceptée, Comparator a terminé avec succès et le verdict final du red-team est resté `PASS`**.

Les détails, les frontières de confiance restantes et les notes de provenance figurent dans [`FINAL_RED_TEAM_AUDIT.md`](FINAL_RED_TEAM_AUDIT.md).

## Choisissez votre niveau de vérification

### 5 minutes — vérifier les preuves enregistrées

Il s’agit d’un **contrôle rapide des preuves disponibles**, et non d’une nouvelle reproduction complète.

1. Ouvrez `NAVIER_STOKES_AUDIT.md`.
2. Vérifiez le journal Comparator :

```bash
grep -E "nanoda kernel accepts|Lean default kernel accepts|Your solution is okay|Finished with result" \
  audit-artifacts/logs/comparator-systemd.log
cat audit-artifacts/logs/lake-build-global.exit
```

Les lignes importantes attendues sont :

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

La compilation globale du dépôt s’est également terminée par :

```text
Build completed successfully (11251 jobs).
exit code: 0
```

### 30 minutes — recompiler la chaîne sémantique indépendante

Clonez le commit OpenAI exact à côté de ce dépôt d’audit puis compilez les trois petits fichiers :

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

Si ces commandes réussissent, votre propre noyau Lean a revérifié la spécification indépendante, le pont Comparator→Clay et la composition finale OpenAI→Clay.

### Vérification complète — reproduire toute la chaîne

Pour une indépendance maximale : clonez le commit OpenAI fixé, récupérez le cache Mathlib fixé, exécutez le `lake build` complet, lancez le Comparator officiel avec `ComparatorChallenges/NavierStokes.json`, vérifiez l’export avec nanoda et le noyau Lean, puis compilez `ClaySpec.lean`, `Gap.lean` et `Adapter.lean`.

Les preuves enregistrées et la provenance sont dans `NAVIER_STOKES_AUDIT.md` et `audit-artifacts/logs/`.

## Pourquoi Lean fournit-il une garantie forte ?

Lean n’accepte pas un théorème parce qu’il « semble convaincant ». Un petit programme de confiance, le **noyau**, vérifie l’objet de preuve par rapport au type formel exact du théorème.

Attention : Lean peut compiler un fichier contenant `sorry`. Ainsi, **« `lake build` a réussi » ne suffit pas**.

L’audit vérifie aussi la fermeture axiomatique avec `#print axioms`, que les `sorry` restants sont uniquement les trous intentionnels de la Challenge, que `ComparatorSolution` dérive les théorèmes depuis la construction OpenAI, que le Comparator officiel accepte la soumission, et que nanoda accepte indépendamment la preuve exportée.

Les axiomes rapportés pour les théorèmes finaux sont exactement :

```text
[propext, Classical.choice, Quot.sound]
```

## Pourquoi le Comparator est-il important ?

Le Comparator sépare la **Challenge** de la **Solution**. La configuration fixée sélectionne exactement les deux théorèmes Navier–Stokes, utilise `NavierStokes.ComparatorSolution`, active nanoda et n’autorise que les trois axiomes ci-dessus. Il empêche ainsi la solution de modifier silencieusement l’énoncé qu’elle doit prouver.

## Pourquoi nanoda ?

La même preuve exportée est contrôlée par deux implémentations :

```text
proof export ──→ Lean kernel ──→ accepted
            └──→ nanoda      ──→ accepted
```

Cela ne rend pas tout bug impossible, mais réduit la dépendance à un seul vérificateur.

## La question décisive : le théorème Comparator est-il vraiment celui de Clay ?

`semantic-gap-audit/ClaySpec.lean` a été écrit à partir du texte officiel Fefferman/Clay et n’importe que Mathlib. Il n’importe pas la preuve OpenAI.

`semantic-gap-audit/Gap.lean` n’importe directement que :

```lean
import ClaySpec
import NavierStokes.ComparatorDefinitions
```

Il prouve les correspondances non littérales : dérivées de coordonnées / dérivées de Fréchet, divergence, convection, Laplacien, gradient de pression, dérivée temporelle, décroissance, périodicité et énergie.

Pour une affirmation de **non-existence**, la direction logique cruciale est :

```text
données Comparator admissibles  →  données Clay admissibles
solution Clay                    →  solution Comparator
```

Les théorèmes finaux sont :

```lean
SemanticGap.ComparatorOptionC_to_ClayOptionC :
  ComparatorOptionC → ClayOptionC

SemanticGap.ComparatorOptionD_to_ClayOptionD :
  ComparatorOptionD → ClayOptionD

SemanticGapAdapter.openAI_to_ClayOptionC : ClaySpec.ClayOptionC
SemanticGapAdapter.openAI_to_ClayOptionD : ClaySpec.ClayOptionD
```

## Que reste-t-il à juger humainement ?

Il reste une frontière inévitable :

```text
texte mathématique de Fefferman  →  ClaySpec.lean
```

L’audit garde cette surface petite : `ClaySpec.lean` compte 228 lignes. Les choix interprétatifs explicites sont notamment `ContDiffOn ℝ ∞` pour la régularité sur le demi-espace fermé, les mots finis de directions de coordonnées pour les multi-indices, et la norme euclidienne pour les valeurs absolues vectorielles.

Voir `semantic-gap-audit/CLAUSE_COMPARISON.md`.

## Que signifie le PASS ?

Le PASS technique signifie qu’au commit OpenAI fixé, les théorèmes acceptés par Lean, le Comparator officiel et nanoda impliquent les options (C) et (D) d’une spécification Lean indépendante de l’énoncé Fefferman/Clay pertinent, sous réserve des frontières d’interprétation humaines explicitement documentées.

Il ne signifie pas que le Clay Mathematics Institute a officiellement accepté le résultat ou attribué le Millennium Prize.

## Fichiers à lire d’abord

1. `NAVIER_STOKES_AUDIT.md`
2. `semantic-gap-audit/CLAUSE_COMPARISON.md`
3. `semantic-gap-audit/ClaySpec.lean`
4. `semantic-gap-audit/Gap.lean`
5. `audit-artifacts/logs/comparator-systemd.log`

## Baseline fixée

```text
OpenAI commit: 8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538
Lean:          v4.34.0-rc2
Lean commit:   6a10ac8c22beadecabdbb0919c2b50214762f91d
Mathlib:       85e3a25e006c35636f0e53b0e9296caca2685bc0
Comparator:    19e111e2141cf333c7daff0f64c5f24acc91dd2e
```

---

## Petit glossaire pour débutants

- **Théorème** — un énoncé mathématique accompagné d'une preuve.
- **Lean** — un assistant de preuve qui permet d'écrire des mathématiques dans un langage vérifiable par une machine.
- **Noyau (kernel)** — la petite partie de confiance qui contrôle qu'un objet de preuve a bien le type du théorème annoncé.
- **Build / compilation** — ici, demander à Lean d'élaborer et de vérifier les fichiers. Un fichier avec `sorry` peut toutefois être compilé, d'où le contrôle supplémentaire des axiomes.
- **`sorry`** — un emplacement explicite pour une preuve manquante.
- **Axiome** — une hypothèse admise sans preuve à l'intérieur du développement.
- **Comparator** — système externe qui vérifie que la Solution prouve exactement le théorème de la Challenge et respecte la liste d'axiomes autorisés.
- **nanoda** — second vérificateur qui recontrôle la preuve Lean exportée indépendamment du noyau Lean standard.
- **Commit** — photographie exacte d'un dépôt Git.
- **Hash SHA-256** — empreinte d'un fichier permettant de détecter toute modification.
- **`ClaySpec.lean`** — transcription formelle indépendante de l'énoncé Clay/Fefferman utilisée par l'audit.
- **`Gap.lean`** — preuve formelle que la formulation Comparator implique la formulation Clay indépendante.
- **`Adapter.lean`** — composition finale entre les théorèmes OpenAI et le pont sémantique indépendant.

## Licence et citation

Le code Lean/source original créé spécifiquement pour cet audit est placé sous
[Apache License 2.0](LICENSES/Apache-2.0.txt). Les rapports, la documentation et
les traductions originales de l'audit sont placés sous
[Creative Commons Attribution 4.0 International](LICENSES/CC-BY-4.0.txt)
(CC BY 4.0).

La réutilisation, la modification, la redistribution et l'usage commercial sont
autorisés selon la licence applicable ; l'attribution est obligatoire. Si un
travail académique ou technique utilise, analyse, adapte ou repose de manière
substantielle sur cet audit, sa formalisation ou ses résultats, veuillez citer
ce dépôt à l'aide de [CITATION.cff](CITATION.cff). Cette citation ne remplace pas
la citation ou l'attribution appropriée du travail OpenAI en amont ni des autres
sources tierces.

> Francesco Antonio De Luca (2026). “Independent Verification of OpenAI's
> Navier–Stokes Formal Proof.” Version 1.0.1. GitHub repository.
> <https://github.com/francescoantoniodeluca/navier-stokes-formal-audit>

Les éléments tiers conservent leurs droits et licences d'origine. Voir
[THIRD_PARTY.md](THIRD_PARTY.md) et [LICENSE.md](LICENSE.md).
