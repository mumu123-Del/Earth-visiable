# Audit indépendant : équations de Navier–Stokes, alternative (C)

Audit de la formalisation Lean publiée par OpenAI le 8 septembre 2026
(`openai/NavierStokesAndEuler`, commit `f9e8bc5b38b6e212696e8a30e3e91517af887bbd`).

Auteur : Dominic Gravel — ORCID [0009-0004-2819-2902](https://orcid.org/0009-0004-2819-2902).
Rédaction assistée par Claude (Anthropic) et ChatGPT (OpenAI).

## Question étudiée

Le théorème Lean `NavierStokes.Comparator.navier_stokes_breakdown_R3` permet-il de déduire l'alternative (C) de la formulation officielle de Fefferman, sous les hypothèses spécifiées par celle-ci ?

La preuve de rupture formalisée reste attribuée à ses auteurs. Ce dépôt documente un audit de son énoncé et de sa correspondance avec le problème officiel. L'alternative (D) est considérée séparément dans le protocole; les alternatives non forcées (A) et (B) ne sont pas l'objet de cet audit.

## État des vérifications automatisées

Le dépôt distingue les vérifications réalisées des étapes prévues. Les résultats doivent être rattachés à une révision et aux journaux correspondants.

État documentaire au 22 décembre 2026 (UTC), révision du dépôt `6d74dd2514e7a07ad5b4ca517d3e93fee6023594` :

- [Exécution 39364331013](https://github.com/dominicgravel10-png/navier-stokes-audit/actions/runs/39364331013) : compilation du dépôt OpenAI épinglé terminée avec succès selon les métadonnées GitHub Actions.
- [Exécution 39364331009](https://github.com/dominicgravel10-png/navier-stokes-audit/actions/runs/39364331009) : audit autonome interrompu à l'étape des versions et dépendances. La compilation, l'inventaire et la vérification des cibles ont été ignorés.

La configuration `certification.yml` compile le dépôt OpenAI épinglé. La configuration `certification-autonome.yml` est déclenchée manuellement ou lors d'une modification de ce workflow sur `main`. Elle prévoit un inventaire textuel et un contrôle conditionnel des cibles. L'absence du fichier `audit/AuditTargets.lean` est signalée par « NON VERIFIE » si cette étape est atteinte; cette absence ne provoque pas, à elle seule, l'échec du workflow.

## Protocole de vérification formelle

| Contrôle prévu | État attesté par les exécutions ci-dessus |
|---|---|
| Compilation Lean des cibles du dépôt OpenAI épinglé | Succès de l'étape de compilation dans l'exécution 39364331013 |
| Transfert entre l'énoncé de référence et celui du théorème vérifié, avec conservation du diff de référence | Non attesté par ces deux exécutions |
| Pont de régularité au bord | Non attesté par ces deux exécutions |
| Inventaire transitif des axiomes des théorèmes cibles, comparé à une liste autorisée | Non attesté par ces deux exécutions |

Une recherche textuelle de marqueurs tels que `sorry` est un diagnostic, non une preuve d'absence d'axiomes. Un contrôle `#print axioms` doit nommer les déclarations effectivement visées et faire l'objet d'une comparaison explicite avec la liste des axiomes autorisés. Le protocole retient `propext`, `Classical.choice` et `Quot.sound`.

Un code de sortie positif, pris isolément, ne certifie ni les cibles non exécutées ni les étapes ignorées. Une défaillance d'infrastructure ne constitue pas une réfutation mathématique.

## Correspondance avec la formulation Clay

La question mathématique est distincte de la compilation. Pour transférer un théorème de non-existence, les données témoins du théorème formel doivent satisfaire les exigences de la formulation cible, et toute solution admissible au sens de celle-ci pour ces mêmes données doit appartenir à la classe exclue par le théorème formel.

Les points à établir pour (C) comprennent la régularité sur le demi-espace temporel fermé, l'identification des opérateurs différentiels, les conditions initiales et de décroissance des données, ainsi que l'intégrabilité et la borne d'énergie uniforme. Pour (D), il faut traiter séparément les conditions de périodicité et la lecture des errata officiels.

Ce transfert nécessite une justification mathématique propre. La vérification du noyau Lean ne constitue pas par elle-même une attestation de la fidélité à un texte mathématique externe.

## Périmètre et attribution

La compilation du projet, la vérification indépendante de termes de preuve exportés, l'identification des énoncés formels et le transfert vers la formulation officielle sont des contrôles distincts. La vérification indépendante d'un export ne fait pas partie du périmètre attesté par les exécutions recensées ici. Aucune certification extérieure ne doit être attribuée implicitement à ce dépôt.

La comparaison entre la preuve écrite et sa formalisation est également distincte. Bastounis, Circelli et Hansen ont relevé des écarts entre le texte et certains lemmes formalisés (arXiv:2610.08144). Le succès d'une compilation ne certifie pas les formulations du PDF qui n'ont pas été formalisées.

L'audit ne constitue ni une nouvelle preuve de rupture, ni une reconnaissance institutionnelle. Il ne prétend pas résoudre les alternatives non forcées.

## Sources

- [OpenAI, NavierStokesAndEuler, commit f9e8bc5](https://github.com/openai/NavierStokesAndEuler/tree/f9e8bc5b38b6e212696e8a30e3e91517af887bbd).
- [Formal Conjectures, référence 8bf45ed](https://github.com/google-deepmind/formal-conjectures/tree/8bf45ed).
- [Clay Mathematics Institute, Navier–Stokes : existence et régularité](https://www.claymath.org/millennium/navier-stokes-equation/).
- A. Bastounis, F. Circelli et A. C. Hansen, [Navier–Stokes lost in translation](https://arxiv.org/abs/2610.08144).
