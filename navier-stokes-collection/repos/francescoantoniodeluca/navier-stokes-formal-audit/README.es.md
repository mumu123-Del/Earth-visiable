[English](README.md) · [Français](README.fr.md) · [Italiano](README.it.md) · [中文](README.zh-CN.md) · [العربية](README.ar.md) · [Русский](README.ru.md) · [Deutsch](README.de.md) · [Español](README.es.md) · [한국어](README.ko.md) · [日本語](README.ja.md) · [Português](README.pt.md)


<p align="center">
  <a href="https://openai.com/index/navier-stokes-solution/">
    <img src="https://images.ctfassets.net/kftzwdyauwt9/75EbpsuBOy5LbUgCppWXD1/88da8c19dcf76d6f4f8fd7485dcb6346/navier-stokes-light-master.png?w=1920&q=80&fm=webp" alt="OpenAI Navier–Stokes vortex visualization" width="920">
  </a>
</p>

<p align="center"><em>Visualización de OpenAI del mecanismo de vórtice descrito en su anuncio sobre Navier–Stokes. <a href="https://openai.com/index/navier-stokes-solution/">OpenAI source</a>.</em></p>

# Guía para no programadores: cómo verificar el resultado formal de Navier–Stokes de OpenAI

> **No necesitas saber programar, conocer Lean ni dominar la mecánica de fluidos para entender qué se verifica aquí.** Esta página empieza desde cero y después ofrece tres niveles de comprobación: 5 minutos para revisar la evidencia, unos 30 minutos para hacer una nueva comprobación automática y una reproducción completa.

## Prueba upstream auditada

- Repositorio oficial: [`openai/NavierStokesAndEuler`](https://github.com/openai/NavierStokesAndEuler)
- Commit exacto auditado: [`8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538`](https://github.com/openai/NavierStokesAndEuler/commit/8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538)
- Página oficial de OpenAI: [On the Navier–Stokes Millennium Prize Problem](https://openai.com/index/navier-stokes-solution/)

Este repositorio es una auditoría independiente de la prueba formal de OpenAI en el commit exacto indicado. No es un repositorio oficial de OpenAI.


## 🔎 Verificar rápidamente el resultado

Si quieres revisar primero las evidencias más importantes, empieza por estos archivos:

| | File |
|---|---|
| **Auditoría adversarial final** | [`FINAL_RED_TEAM_AUDIT.md`](FINAL_RED_TEAM_AUDIT.md) |
| **Auditoría técnica completa** | [`NAVIER_STOKES_AUDIT.md`](NAVIER_STOKES_AUDIT.md) |
| **Comparación cláusula por cláusula Clay ↔ Comparator** | [`semantic-gap-audit/CLAUSE_COMPARISON.md`](semantic-gap-audit/CLAUSE_COMPARISON.md) |
| **Especificación Clay independiente** | [`semantic-gap-audit/ClaySpec.lean`](semantic-gap-audit/ClaySpec.lean) |
| **Puente semántico independiente** | [`semantic-gap-audit/Gap.lean`](semantic-gap-audit/Gap.lean) |
| **Composición extremo a extremo OpenAI → Clay** | [`semantic-gap-audit/Adapter.lean`](semantic-gap-audit/Adapter.lean) |
| **Registro Comparator + nanoda + kernel Lean** | [`audit-artifacts/logs/comparator-systemd.log`](audit-artifacts/logs/comparator-systemd.log) |
| **Código de salida del build global** | [`audit-artifacts/logs/lake-build-global.exit`](audit-artifacts/logs/lake-build-global.exit) |


## Empecemos desde cero: ¿qué es el problema de Navier–Stokes?

Las ecuaciones de Navier–Stokes son ecuaciones matemáticas que describen el movimiento de los fluidos. De forma muy aproximada, describen cómo evolucionan magnitudes como la velocidad y la presión de un fluido.

La parte famosa y difícil no es escribir las ecuaciones. La pregunta es si, en tres dimensiones espaciales, unos datos iniciales suficientemente regulares siempre producen una solución que permanece regular para todo tiempo futuro, o si puede aparecer una singularidad real, un “breakdown”.

Este es uno de los **Problemas del Milenio** del Clay Mathematics Institute. El enunciado oficial de Charles Fefferman contempla varias alternativas aceptables. La formalización de OpenAI que se audita aquí apunta a las dos alternativas de **breakdown**, llamadas **(C)** y **(D)**:

- **(C)** se refiere al espacio completo `ℝ³` y a una clase de soluciones con energía uniformemente acotada;
- **(D)** se refiere al caso periódico, el toro tridimensional `ℝ³/ℤ³`.

Por tanto, “resolver el problema” aquí no significa calcular una simulación concreta. Significa demostrar una afirmación matemática general: que existen datos suaves admisibles para los que no existe la solución global suave exigida.

## ¿Qué publicó OpenAI?

OpenAI publicó un gran desarrollo matemático formalizado en el asistente de pruebas Lean. Al final aparecen dos teoremas destinados a establecer las alternativas Clay (C) y (D).

En un artículo matemático tradicional, expertos humanos leen la demostración. Una **demostración formal** añade una segunda capa: cada paso lógico se expresa en un lenguaje suficientemente preciso para que un pequeño verificador pueda comprobarlo.

Ese verificador es el **kernel de Lean**.

```text
artículo tradicional
    humanos revisan los argumentos

demostración formal Lean
    el matemático escribe la prueba
              ↓
    Lean crea un objeto de prueba preciso
              ↓
    el kernel comprueba cada dependencia lógica
```

Si falta un paso necesario, el teorema final no puede construirse — salvo que se introduzca explícitamente una suposición o un marcador como `sorry`. Por eso esta auditoría no se limita a ejecutar `lake build`: también inspecciona los axiomas reales de los teoremas finales y la ubicación de los `sorry` intencionados.

## ¿Qué puede garantizar realmente Lean?

Si Lean acepta una prueba del enunciado formal `X`, entonces, dentro del pequeño kernel de confianza y de los axiomas declarados, existe una garantía muy fuerte de que el objeto de prueba demuestra realmente **X**.

Pero queda otra pregunta:

> **¿X es realmente la traducción correcta del problema escrito en el PDF oficial de Clay?**

Un asistente de pruebas no puede resolver esto leyendo por sí solo prosa matemática. Por eso la auditoría separa tres comprobaciones:

```text
A. ¿OpenAI construyó realmente una prueba aceptada por el kernel?
B. ¿El teorema de OpenAI es exactamente el requerido por la Challenge de Comparator?
C. ¿El enunciado Comparator implica realmente una formalización independiente del enunciado Clay?
```

## La cadena completa, sin jerga

```text
1. construcción matemática de OpenAI
              ↓
2. teoremas finales de Lean
              ↓
3. Comparator verifica el teorema exacto solicitado
              ↓
4. kernel de Lean + verificador independiente nanoda aceptan la prueba
              ↓
5. Gap.lean independiente demuestra Comparator → ClaySpec
              ↓
6. Adapter.lean compone todo en ClayOptionC y ClayOptionD
```

El último archivo contiene teoremas Lean reales:

```lean
SemanticGapAdapter.openAI_to_ClayOptionC : ClaySpec.ClayOptionC
SemanticGapAdapter.openAI_to_ClayOptionD : ClaySpec.ClayOptionD
```

Cuando `Adapter.lean` es aceptado, Lean comprueba la **composición de toda la cadena formal**. Si un teorema anterior tiene el tipo equivocado, el puente semántico va en la dirección lógica incorrecta o falta una hipótesis, el término final no supera el type-checking.

## ¿Por qué existe una `ClaySpec.lean` independiente?

Sería circular pedir al propio código de OpenAI que decidiera qué significa el enunciado Clay. Por eso la auditoría contiene una `ClaySpec.lean` separada, de unas 228 líneas, escrita a partir del enunciado Fefferman/Clay e importando únicamente Mathlib.

Después `Gap.lean` debe demostrar formalmente que la formulación Comparator es suficientemente fuerte para implicar esa formulación Clay independiente. Allí se comprueban diferencias como derivadas coordenadas frente a derivadas de Fréchet, divergencia, convección, Laplaciano, gradiente de presión, decaimiento, periodicidad y energía.

## ¿Qué no puede delegarse completamente a una máquina?

Queda una frontera humana inevitable:

```text
PDF oficial de Fefferman
          ↓
     ClaySpec.lean
```

El kernel puede comprobar todo lo que ocurre **después** de escribir el enunciado formal, pero no puede decidir por sí solo si una frase del PDF fue traducida incorrectamente. Por eso la auditoría mantiene esta superficie pequeña y documenta explícitamente las decisiones interpretativas.

## Qué significa “PASS” — y qué no significa

Aquí **PASS** significa que, en las versiones exactas fijadas por la auditoría, la cadena de OpenAI construye, Comparator acepta los teoremas presentados, el kernel de Lean y nanoda aceptan la prueba, el puente independiente Comparator→Clay compila y los teoremas finales OpenAI→`ClayOptionC` / `ClayOptionD` son aceptados usando únicamente los axiomas permitidos declarados.

No significa que el Clay Mathematics Institute haya aceptado oficialmente el resultado, terminado su propia revisión o concedido el Premio del Milenio.

Para una persona no programadora, la idea esencial es: **la cadena formal comprobada por máquinas puede reproducirse; la traducción del texto matemático original a `ClaySpec.lean` sigue siendo una superficie humana pequeña que merece revisión matemática independiente.**

## ¿Qué se verifica?

```text
construcción matemática de OpenAI
            ↓
       teoremas Lean
            ↓
     ComparatorSolution
            ↓
 Comparator oficial + kernel Lean + nanoda
            ↓
  enunciado Comparator exacto
            ↓
    Gap.lean independiente
            ↓
  ClaySpec.lean independiente
            ↓
      opciones Clay (C) y (D)
```

La idea esencial es separar dos preguntas: **¿la prueba es correcta?** y **¿el enunciado demostrado corresponde realmente al enunciado de Clay?**

El kernel de Lean puede garantizar que un término de prueba demuestra exactamente el teorema formalizado. Por sí solo no puede saber si ese teorema es la transcripción correcta de un texto matemático en PDF. Por eso este audit contiene una `ClaySpec.lean` escrita de forma independiente y un pequeño puente formal, `Gap.lean`.


## Una segunda auditoría intentó refutar el PASS

Después de la primera auditoría se realizó una segunda revisión **adversarial**, con el objetivo explícito de encontrar una razón por la que el PASS pudiera ser incorrecto.

La revisión encontró realmente problemas de documentación/procedencia de herramientas. Se corrigieron. Después se repitió la verificación crítica con herramientas identificadas explícitamente y **nanoda aceptó la solución, el kernel de Lean la aceptó, Comparator terminó con éxito y el veredicto final del red-team siguió siendo `PASS`**.

Los detalles, los límites de confianza restantes y las notas de procedencia están en [`FINAL_RED_TEAM_AUDIT.md`](FINAL_RED_TEAM_AUDIT.md).

## Elige tu nivel de verificación

### 5 minutos — comprobar la evidencia registrada

Es una **comprobación rápida de la evidencia**, no una reproducción completa nueva.

1. Abre `NAVIER_STOKES_AUDIT.md`.
2. Comprueba el log de Comparator:

```bash
grep -E "nanoda kernel accepts|Lean default kernel accepts|Your solution is okay|Finished with result" \
  audit-artifacts/logs/comparator-systemd.log
cat audit-artifacts/logs/lake-build-global.exit
```

Las líneas decisivas esperadas son:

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

La compilación global también terminó con:

```text
Build completed successfully (11251 jobs).
exit code: 0
```

### 30 minutos — recompilar la cadena semántica independiente

Clona el commit exacto de OpenAI junto a este repositorio y compila los tres archivos pequeños:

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

Si los comandos terminan correctamente, tu propio kernel de Lean habrá vuelto a verificar la especificación independiente, el puente Comparator→Clay y la composición final OpenAI→Clay.

### Verificación completa — reproducir toda la cadena

Para el máximo nivel de independencia: clona el commit fijado de OpenAI, recupera la caché de Mathlib fijada, ejecuta el `lake build` completo, ejecuta el Comparator oficial con `ComparatorChallenges/NavierStokes.json`, verifica el export con nanoda y el kernel de Lean y, por último, compila `ClaySpec.lean`, `Gap.lean` y `Adapter.lean`.

La evidencia y la procedencia registradas están en `NAVIER_STOKES_AUDIT.md` y `audit-artifacts/logs/`.

## ¿Por qué Lean ofrece una garantía fuerte?

Lean no acepta un teorema porque “parezca convincente”. Un pequeño programa de confianza, el **kernel**, comprueba el objeto de prueba frente al tipo formal exacto del teorema.

Pero Lean puede compilar un archivo que contenga `sorry`. Por tanto, **“`lake build` terminó bien” no basta**.

Este audit también comprueba `#print axioms`, que los `sorry` restantes sean únicamente los huecos intencionales de la Challenge, que `ComparatorSolution` derive los teoremas de la construcción OpenAI, que el Comparator oficial acepte la submission y que nanoda acepte de forma independiente la prueba exportada.

Los axiomas reportados para los teoremas finales son exactamente:

```text
[propext, Classical.choice, Quot.sound]
```

## ¿Por qué importa Comparator?

Comparator separa la **Challenge** de la **Solution**. La configuración fijada selecciona exactamente los dos teoremas de Navier–Stokes, usa `NavierStokes.ComparatorSolution`, habilita nanoda y solo permite los tres axiomas anteriores. Esto evita que la solución cambie silenciosamente el teorema que debe demostrar.

## ¿Por qué nanoda?

La misma prueba exportada se comprueba con dos implementaciones:

```text
proof export ──→ Lean kernel ──→ accepted
            └──→ nanoda      ──→ accepted
```

## La pregunta decisiva: ¿el teorema de Comparator es realmente el de Clay?

`semantic-gap-audit/ClaySpec.lean` se escribió a partir del texto oficial de Fefferman/Clay y solo importa Mathlib. No importa la prueba de OpenAI.

`semantic-gap-audit/Gap.lean` importa directamente solo:

```lean
import ClaySpec
import NavierStokes.ComparatorDefinitions
```

y demuestra las correspondencias no literales entre ambas formulaciones: derivadas de coordenadas y de Fréchet, divergencia, convección, Laplaciano, gradiente de presión, derivada temporal, decaimiento, periodicidad y energía.

Para una afirmación de **no existencia**, la dirección lógica crucial es:

```text
datos admitidos por Comparator  →  datos admitidos por Clay
solución Clay                   →  solución Comparator
```

Los teoremas finales son:

```lean
SemanticGap.ComparatorOptionC_to_ClayOptionC :
  ComparatorOptionC → ClayOptionC

SemanticGap.ComparatorOptionD_to_ClayOptionD :
  ComparatorOptionD → ClayOptionD

SemanticGapAdapter.openAI_to_ClayOptionC : ClaySpec.ClayOptionC
SemanticGapAdapter.openAI_to_ClayOptionD : ClaySpec.ClayOptionD
```

## ¿Qué sigue dependiendo del juicio humano?

Queda una frontera inevitable:

```text
texto matemático de Fefferman  →  ClaySpec.lean
```

El audit mantiene pequeña esta superficie: `ClaySpec.lean` tiene 228 líneas. Las principales decisiones interpretativas se documentan explícitamente en `semantic-gap-audit/CLAUSE_COMPARISON.md`.

## ¿Qué significa el PASS?

El PASS técnico significa que, en el commit fijado de OpenAI, los teoremas aceptados por Lean, el Comparator oficial y nanoda implican las opciones (C) y (D) de una especificación Lean independiente del enunciado relevante de Fefferman/Clay, sujeta a las fronteras de interpretación humanas documentadas.

No significa que el Clay Mathematics Institute haya aceptado oficialmente el resultado ni concedido el Millennium Prize.

## Archivos para empezar

1. `NAVIER_STOKES_AUDIT.md`
2. `semantic-gap-audit/CLAUSE_COMPARISON.md`
3. `semantic-gap-audit/ClaySpec.lean`
4. `semantic-gap-audit/Gap.lean`
5. `audit-artifacts/logs/comparator-systemd.log`

## Baseline fijada

```text
OpenAI commit: 8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538
Lean:          v4.34.0-rc2
Lean commit:   6a10ac8c22beadecabdbb0919c2b50214762f91d
Mathlib:       85e3a25e006c35636f0e53b0e9296caca2685bc0
Comparator:    19e111e2141cf333c7daff0f64c5f24acc91dd2e
```

---

## Glosario para empezar desde cero

- **Teorema** — afirmación matemática acompañada de una demostración.
- **Lean** — asistente de pruebas para escribir matemáticas en un lenguaje verificable por máquina.
- **Kernel** — pequeña parte de confianza de Lean que comprueba los objetos de prueba.
- **Build / compilar** — pedir a Lean que procese y compruebe los archivos; un archivo con `sorry` puede compilar, por lo que también se revisan los axiomas.
- **`sorry`** — marcador explícito de una prueba todavía ausente.
- **Axioma** — supuesto utilizado sin demostrarse dentro del desarrollo.
- **Comparator** — sistema externo que comprueba Challenge, Solution y axiomas permitidos.
- **nanoda** — segundo verificador de la prueba Lean exportada.
- **Commit** — instantánea exacta de un repositorio Git.
- **SHA-256** — huella digital de un archivo.
- **`ClaySpec.lean`** — transcripción formal independiente del enunciado Clay/Fefferman.
- **`Gap.lean`** — demostración formal Comparator → especificación Clay independiente.
- **`Adapter.lean`** — composición final con los teoremas de OpenAI.

## Licencia y cita

El código Lean/fuente original creado específicamente para esta auditoría se
publica bajo la [Apache License 2.0](LICENSES/Apache-2.0.txt). Los informes, la
documentación y las traducciones originales de la auditoría se publican bajo
[Creative Commons Attribution 4.0 International](LICENSES/CC-BY-4.0.txt)
(CC BY 4.0).

Se permiten la reutilización, modificación, redistribución y el uso comercial
según la licencia aplicable; la atribución es obligatoria. Si un trabajo
académico o técnico usa, comenta, adapta o depende sustancialmente de esta
auditoría, su formalización o sus resultados, cita este repositorio mediante
[CITATION.cff](CITATION.cff). Citar la auditoría no sustituye la cita o
atribución adecuada del trabajo upstream de OpenAI ni de otras fuentes de
terceros.

> Francesco Antonio De Luca (2026). “Independent Verification of OpenAI's
> Navier–Stokes Formal Proof.” Version 1.0.1. GitHub repository.
> <https://github.com/francescoantoniodeluca/navier-stokes-formal-audit>

Los materiales de terceros conservan sus derechos y licencias originales.
Consulta [THIRD_PARTY.md](THIRD_PARTY.md) y [LICENSE.md](LICENSE.md).
