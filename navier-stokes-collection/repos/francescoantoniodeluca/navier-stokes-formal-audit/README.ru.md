[English](README.md) · [Français](README.fr.md) · [Italiano](README.it.md) · [中文](README.zh-CN.md) · [العربية](README.ar.md) · [Русский](README.ru.md) · [Deutsch](README.de.md) · [Español](README.es.md) · [한국어](README.ko.md) · [日本語](README.ja.md) · [Português](README.pt.md)


<p align="center">
  <a href="https://openai.com/index/navier-stokes-solution/">
    <img src="https://images.ctfassets.net/kftzwdyauwt9/75EbpsuBOy5LbUgCppWXD1/88da8c19dcf76d6f4f8fd7485dcb6346/navier-stokes-light-master.png?w=1920&q=80&fm=webp" alt="OpenAI Navier–Stokes vortex visualization" width="920">
  </a>
</p>

<p align="center"><em>Визуализация OpenAI вихревого механизма из объявления о Navier–Stokes. <a href="https://openai.com/index/navier-stokes-solution/">OpenAI source</a>.</em></p>

# Руководство для непрограммистов: как проверить формальный результат OpenAI по Навье—Стоксу

> **Чтобы понять эту проверку, не нужно уметь программировать, знать Lean или владеть продвинутой гидродинамикой.** Сначала здесь объясняется сама задача, затем — что именно сделала OpenAI и почему формальная проверка имеет смысл. После этого можно выбрать проверку на 5 минут, примерно на 30 минут или полное воспроизведение.

## Проверенная исходная формализация

- Официальный репозиторий: [`openai/NavierStokesAndEuler`](https://github.com/openai/NavierStokesAndEuler)
- Точный проверенный commit: [`8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538`](https://github.com/openai/NavierStokesAndEuler/commit/8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538)
- Официальная страница OpenAI: [On the Navier–Stokes Millennium Prize Problem](https://openai.com/index/navier-stokes-solution/)

Этот репозиторий является независимым аудитом формального доказательства OpenAI в указанном commit и не является официальным репозиторием OpenAI.


## 🔎 Быстрая проверка результата

Если вы хотите сначала посмотреть самые важные свидетельства, начните с этих файлов:

| | File |
|---|---|
| **Итоговый состязательный аудит** | [`FINAL_RED_TEAM_AUDIT.md`](FINAL_RED_TEAM_AUDIT.md) |
| **Полный технический аудит** | [`NAVIER_STOKES_AUDIT.md`](NAVIER_STOKES_AUDIT.md) |
| **Построчное сопоставление Clay ↔ Comparator** | [`semantic-gap-audit/CLAUSE_COMPARISON.md`](semantic-gap-audit/CLAUSE_COMPARISON.md) |
| **Независимая спецификация Clay** | [`semantic-gap-audit/ClaySpec.lean`](semantic-gap-audit/ClaySpec.lean) |
| **Независимый семантический мост** | [`semantic-gap-audit/Gap.lean`](semantic-gap-audit/Gap.lean) |
| **Сквозная композиция OpenAI → Clay** | [`semantic-gap-audit/Adapter.lean`](semantic-gap-audit/Adapter.lean) |
| **Лог Comparator + nanoda + ядро Lean** | [`audit-artifacts/logs/comparator-systemd.log`](audit-artifacts/logs/comparator-systemd.log) |
| **Код завершения полной сборки** | [`audit-artifacts/logs/lake-build-global.exit`](audit-artifacts/logs/lake-build-global.exit) |


## С самого начала: что такое задача Навье—Стокса?

Уравнения Навье—Стокса — это математические уравнения, описывающие движение жидкостей и газов. Очень грубо они говорят, как со временем меняются скорость и давление движущейся среды.

Знаменитая нерешённая часть состоит не в том, чтобы записать эти уравнения. Вопрос в том, всегда ли в трёх пространственных измерениях достаточно гладкие начальные данные дают решение, остающееся гладким при всех будущих временах, или может возникнуть настоящая сингулярность — разрушение гладкого решения.

Это одна из **задач тысячелетия** Clay Mathematics Institute. Официальная постановка Чарльза Феффермана допускает несколько вариантов результата. Формализация OpenAI, проверяемая здесь, нацелена на два варианта **breakdown**, традиционно обозначаемые **(C)** и **(D)**:

- **(C)** относится ко всему пространству `ℝ³` и классу решений с равномерно ограниченной энергией;
- **(D)** относится к периодическому случаю, трёхмерному тору `ℝ³/ℤ³`.

Поэтому «решить задачу» здесь — не значит посчитать одну симуляцию потока. Нужно доказать общий математический факт: существуют допустимые гладкие данные, для которых требуемого глобального гладкого решения нет.

## Что опубликовала OpenAI?

OpenAI опубликовала большую математическую конструкцию, формализованную в системе доказательств Lean. В конце находятся две теоремы, предназначенные для доказательства вариантов Clay (C) и (D).

В обычной статье доказательство проверяют люди. **Формальное доказательство** добавляет ещё один уровень: каждый логический шаг записывается настолько точно, что небольшой проверяющий модуль может проверить его автоматически. Этот модуль называется **ядром Lean**.

```text
обычная статья
    люди проверяют рассуждение

формальное доказательство Lean
    математик пишет доказательство
              ↓
    Lean строит точный объект доказательства
              ↓
    ядро проверяет каждую логическую зависимость
```

Если необходимого шага нет, итоговую теорему нельзя построить — кроме случая, когда явно введено допущение или заглушка вроде `sorry`. Поэтому аудит проверяет не только успешный `lake build`, но и реальные аксиомы финальных теорем и расположение намеренных `sorry`.

## Что на самом деле гарантирует Lean?

Если Lean принимает доказательство формального утверждения `X`, то при доверии небольшому ядру и явно перечисленным аксиомам мы получаем очень сильную гарантию, что объект доказательства действительно доказывает **X**.

Но остаётся другой вопрос:

> **Является ли X правильной формализацией текста из официального PDF Clay?**

Система доказательств не может сама решить это, просто прочитав математический текст. Поэтому аудит разделяет три проверки:

```text
A. Построила ли OpenAI доказательство, принятое ядром?
B. Точно ли это теорема, которую требует Challenge Comparator?
C. Действительно ли теорема Comparator влечёт независимо записанную формализацию утверждения Clay?
```

## Вся цепочка простыми словами

```text
1. математическая конструкция OpenAI
              ↓
2. финальные теоремы Lean
              ↓
3. Comparator проверяет точное требуемое утверждение
              ↓
4. ядро Lean + независимый nanoda принимают доказательство
              ↓
5. независимый Gap.lean доказывает Comparator → ClaySpec
              ↓
6. Adapter.lean соединяет всё в ClayOptionC и ClayOptionD
```

В последнем файле находятся настоящие теоремы Lean:

```lean
SemanticGapAdapter.openAI_to_ClayOptionC : ClaySpec.ClayOptionC
SemanticGapAdapter.openAI_to_ClayOptionD : ClaySpec.ClayOptionD
```

Когда `Adapter.lean` принимается, Lean проверяет **композицию всей формальной цепи**. Если более ранняя теорема имеет неправильный тип, мост направлен логически неверно или отсутствует предпосылка, финальный терм не проходит проверку типов.

## Зачем нужна независимая `ClaySpec.lean`?

Было бы круговым рассуждением позволить собственному коду OpenAI определять, что означает формулировка Clay. Поэтому аудит содержит отдельный файл `ClaySpec.lean` примерно на 228 строк, написанный по постановке Fefferman/Clay и импортирующий только Mathlib.

Затем `Gap.lean` формально доказывает, что формулировка Comparator достаточно сильна, чтобы вывести независимую формулировку Clay. Здесь проверяются различия между координатными и производными Фреше, дивергенцией, конвективным членом, лапласианом, градиентом давления, условиями убывания, периодичностью и энергией.

## Что всё ещё требует человеческой проверки?

Остаётся неизбежная граница:

```text
официальный PDF Fefferman
          ↓
     ClaySpec.lean
```

Ядро проверяет всё **после** того, как формальное утверждение уже записано, но не может само обнаружить неверный перевод фразы из PDF. Поэтому эта поверхность намеренно мала и документирована.

## Что означает PASS — и чего он не означает

**PASS** означает, что на зафиксированных версиях цепь OpenAI строится, Comparator принимает теоремы, ядро Lean и nanoda принимают доказательство, независимый мост Comparator→Clay компилируется, а финальные теоремы OpenAI→`ClayOptionC` / `ClayOptionD` принимаются только с заявленными разрешёнными аксиомами.

Это **не** означает официального принятия результата Clay Mathematics Institute, завершения его собственной экспертизы или присуждения премии.

Главная мысль для непрограммиста: **машинно проверяемую формальную цепочку можно воспроизвести независимо; перевод исходного математического текста в `ClaySpec.lean` остаётся небольшой и видимой областью для человеческой математической проверки.**

## Что именно проверяется?

```text
математическая конструкция OpenAI
            ↓
        теоремы Lean
            ↓
     ComparatorSolution
            ↓
 официальный Comparator + ядро Lean + nanoda
            ↓
  точное утверждение Comparator
            ↓
    независимый Gap.lean
            ↓
  независимый ClaySpec.lean
            ↓
      варианты Clay (C) и (D)
```

Ключевая идея — разделить два вопроса: **корректно ли доказательство?** и **соответствует ли доказанное формальное утверждение задаче Clay?**

Ядро Lean может гарантировать, что терм доказательства имеет точный формальный тип теоремы. Но само по себе оно не знает, является ли этот тип правильной формализацией математического текста из PDF. Поэтому аудит содержит независимо написанный `ClaySpec.lean` и небольшой формальный мост `Gap.lean`.


## Второй аудит пытался опровергнуть PASS

После первого аудита была проведена вторая **состязательная red-team проверка**, специально нацеленная на поиск причины, по которой PASS мог быть ошибочным.

Проверка действительно обнаружила проблемы в документации/происхождении вспомогательных инструментов. Они были исправлены. После этого критическая проверка была повторена с явно идентифицированными инструментами: **nanoda принял доказательство, ядро Lean приняло его, Comparator завершился успешно, а итоговый вердикт red-team остался `PASS`**.

Подробности, оставшиеся границы доверия и сведения о происхождении находятся в [`FINAL_RED_TEAM_AUDIT.md`](FINAL_RED_TEAM_AUDIT.md).

## Выберите уровень проверки

### 5 минут — проверить сохранённые свидетельства

Это **быстрая проверка свидетельств**, а не полное новое воспроизведение.

1. Откройте `NAVIER_STOKES_AUDIT.md`.
2. Проверьте лог Comparator:

```bash
grep -E "nanoda kernel accepts|Lean default kernel accepts|Your solution is okay|Finished with result" \
  audit-artifacts/logs/comparator-systemd.log
cat audit-artifacts/logs/lake-build-global.exit
```

Ожидаемые ключевые строки:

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

Полная сборка репозитория завершилась также так:

```text
Build completed successfully (11251 jobs).
exit code: 0
```

### 30 минут — перекомпилировать независимую семантическую цепочку

Клонируйте точный commit OpenAI рядом с этим репозиторием и соберите три небольших файла аудита:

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

Если команды проходят, ваше собственное ядро Lean повторно проверило независимую спецификацию, мост Comparator→Clay и финальную композицию OpenAI→Clay.

### Полная проверка — воспроизвести всю цепочку

Для максимальной независимости: клонируйте закреплённый commit OpenAI, получите закреплённый кэш Mathlib, выполните полный `lake build`, запустите официальный Comparator с `ComparatorChallenges/NavierStokes.json`, проверьте экспорт через nanoda и ядро Lean, затем скомпилируйте `ClaySpec.lean`, `Gap.lean` и `Adapter.lean`.

Сохранённые свидетельства и provenance находятся в `NAVIER_STOKES_AUDIT.md` и `audit-artifacts/logs/`.

## Почему Lean даёт сильную гарантию?

Lean не принимает теорему потому, что она «выглядит убедительно». Небольшая доверенная программа — **ядро** — проверяет объект доказательства относительно точного формального типа теоремы.

Однако Lean может компилировать файл с `sorry`. Поэтому одного факта **«`lake build` успешен» недостаточно**.

Аудит также проверяет `#print axioms`, происхождение всех `sorry`, что `ComparatorSolution` выводит теоремы из конструкции OpenAI, успешность официального Comparator и независимую проверку nanoda.

Для финальных теорем указаны ровно следующие аксиомы:

```text
[propext, Classical.choice, Quot.sound]
```

## Зачем нужен Comparator?

Comparator разделяет **Challenge** и **Solution**. Закреплённая конфигурация выбирает ровно два теорема Навье—Стокса, использует `NavierStokes.ComparatorSolution`, включает nanoda и разрешает только три указанные аксиомы. Это мешает решению незаметно заменить доказываемое утверждение.

## Зачем nanoda?

Один и тот же экспортированный объект доказательства проверяется двумя реализациями:

```text
proof export ──→ Lean kernel ──→ accepted
            └──→ nanoda      ──→ accepted
```

## Главный вопрос: теорема Comparator действительно совпадает с задачей Clay?

`semantic-gap-audit/ClaySpec.lean` написан по официальному тексту Fefferman/Clay и импортирует только Mathlib. Доказательство OpenAI не импортируется.

`semantic-gap-audit/Gap.lean` напрямую импортирует только:

```lean
import ClaySpec
import NavierStokes.ComparatorDefinitions
```

и формально связывает координатные и фреше-производные, дивергенцию, конвекцию, лапласиан, градиент давления, производную по времени, условия убывания, периодичность и энергию.

Для утверждения о **не существовании** критично направление:

```text
данные Comparator  →  допустимые данные Clay
решение Clay       →  решение Comparator
```

Финальные теоремы:

```lean
SemanticGap.ComparatorOptionC_to_ClayOptionC :
  ComparatorOptionC → ClayOptionC

SemanticGap.ComparatorOptionD_to_ClayOptionD :
  ComparatorOptionD → ClayOptionD

SemanticGapAdapter.openAI_to_ClayOptionC : ClaySpec.ClayOptionC
SemanticGapAdapter.openAI_to_ClayOptionD : ClaySpec.ClayOptionD
```

## Что всё ещё требует человеческого суждения?

Остаётся неизбежная граница:

```text
математический текст Fefferman  →  ClaySpec.lean
```

Аудит делает эту поверхность небольшой: `ClaySpec.lean` содержит 228 строк. Интерпретационные решения документированы в `semantic-gap-audit/CLAUSE_COMPARISON.md`.

## Что означает PASS?

Технический PASS означает: на закреплённом commit OpenAI теоремы, принятые Lean, официальным Comparator и nanoda, влекут варианты (C) и (D) независимо написанной Lean-спецификации соответствующего утверждения Fefferman/Clay при явно документированных человеческих границах интерпретации.

Это не означает официального признания Clay Mathematics Institute или присуждения Millennium Prize.

## С чего начать

1. `NAVIER_STOKES_AUDIT.md`
2. `semantic-gap-audit/CLAUSE_COMPARISON.md`
3. `semantic-gap-audit/ClaySpec.lean`
4. `semantic-gap-audit/Gap.lean`
5. `audit-artifacts/logs/comparator-systemd.log`

## Закреплённая baseline

```text
OpenAI commit: 8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538
Lean:          v4.34.0-rc2
Lean commit:   6a10ac8c22beadecabdbb0919c2b50214762f91d
Mathlib:       85e3a25e006c35636f0e53b0e9296caca2685bc0
Comparator:    19e111e2141cf333c7daff0f64c5f24acc91dd2e
```

---

## Краткий словарь

- **Теорема** — математическое утверждение и его доказательство.
- **Lean** — система формальных доказательств.
- **Kernel / ядро** — небольшой доверенный проверяющий модуль Lean.
- **Build / компиляция** — обработка и проверка формальных файлов; наличие `sorry` требует дополнительного контроля аксиом.
- **`sorry`** — явная заглушка вместо отсутствующего доказательства.
- **Аксиома** — допущение, используемое без внутреннего доказательства.
- **Comparator** — внешний контроль точного совпадения Challenge и Solution и разрешённых аксиом.
- **nanoda** — отдельный проверяющий для экспортированного Lean-доказательства.
- **Commit** — точный снимок Git-репозитория.
- **SHA-256** — цифровой отпечаток файла.
- **`ClaySpec.lean`** — независимая формальная запись постановки Clay/Fefferman.
- **`Gap.lean`** — доказательство Comparator → независимая Clay-спецификация.
- **`Adapter.lean`** — финальная композиция с теоремами OpenAI.

## Лицензия и цитирование

Оригинальный код Lean/исходный код, созданный специально для этого аудита,
лицензируется по [Apache License 2.0](LICENSES/Apache-2.0.txt). Оригинальные
отчёты, документация и переводы аудита лицензируются по
[Creative Commons Attribution 4.0 International](LICENSES/CC-BY-4.0.txt)
(CC BY 4.0).

Повторное использование, изменение, распространение и коммерческое
использование разрешены соответствующей лицензией; указание авторства
обязательно. Если академическая или техническая работа использует, обсуждает,
адаптирует этот аудит, его формализацию или результаты либо существенно на них
опирается, пожалуйста, цитируйте репозиторий по [CITATION.cff](CITATION.cff).
Цитирование аудита не заменяет надлежащее цитирование или атрибуцию исходной
работы OpenAI и других сторонних источников.

> Francesco Antonio De Luca (2026). “Independent Verification of OpenAI's
> Navier–Stokes Formal Proof.” Version 1.0.1. GitHub repository.
> <https://github.com/francescoantoniodeluca/navier-stokes-formal-audit>

Материалы третьих лиц сохраняют исходные права и лицензии. См.
[THIRD_PARTY.md](THIRD_PARTY.md) и [LICENSE.md](LICENSE.md).
