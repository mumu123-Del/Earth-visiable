[English](README.md) · [Français](README.fr.md) · [Italiano](README.it.md) · [中文](README.zh-CN.md) · [العربية](README.ar.md) · [Русский](README.ru.md) · [Deutsch](README.de.md) · [Español](README.es.md) · [한국어](README.ko.md) · [日本語](README.ja.md) · [Português](README.pt.md)


<p align="center">
  <a href="https://openai.com/index/navier-stokes-solution/">
    <img src="https://images.ctfassets.net/kftzwdyauwt9/75EbpsuBOy5LbUgCppWXD1/88da8c19dcf76d6f4f8fd7485dcb6346/navier-stokes-light-master.png?w=1920&q=80&fm=webp" alt="OpenAI Navier–Stokes vortex visualization" width="920">
  </a>
</p>

<p align="center"><em>تصوير OpenAI لآلية الدوامة الموصوفة في إعلان Navier–Stokes. <a href="https://openai.com/index/navier-stokes-solution/">OpenAI source</a>.</em></p>

# دليل لغير المبرمجين: كيف تتحقق من النتيجة الشكلية لـ Navier–Stokes التي نشرتها OpenAI

> **لا تحتاج إلى معرفة البرمجة أو Lean أو ميكانيكا الموائع المتقدمة لفهم ما الذي يجري التحقق منه هنا.** تبدأ هذه الصفحة من أصل المسألة، ثم تعرض ثلاثة مستويات: فحص الأدلة في 5 دقائق، إعادة تحقق آلية في نحو 30 دقيقة، ثم إعادة إنتاج السلسلة كاملة.

## إثبات المنبع الخاضع للتدقيق

- المستودع الرسمي: [`openai/NavierStokesAndEuler`](https://github.com/openai/NavierStokesAndEuler)
- الـ commit الدقيق الذي خضع للتدقيق: [`8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538`](https://github.com/openai/NavierStokesAndEuler/commit/8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538)
- صفحة OpenAI الرسمية: [On the Navier–Stokes Millennium Prize Problem](https://openai.com/index/navier-stokes-solution/)

هذا المستودع تدقيق مستقل للإثبات الشكلي لـ OpenAI عند الـ commit المحدد أعلاه، وليس مستودعًا رسميًا تابعًا لـ OpenAI.


## 🔎 التحقق السريع من النتيجة

إذا أردت البدء بأقوى الأدلة مباشرة، فابدأ بهذه الملفات:

| | File |
|---|---|
| **التدقيق الخصومي النهائي** | [`FINAL_RED_TEAM_AUDIT.md`](FINAL_RED_TEAM_AUDIT.md) |
| **التدقيق التقني الكامل** | [`NAVIER_STOKES_AUDIT.md`](NAVIER_STOKES_AUDIT.md) |
| **مقارنة بندًا ببند بين Clay و Comparator** | [`semantic-gap-audit/CLAUSE_COMPARISON.md`](semantic-gap-audit/CLAUSE_COMPARISON.md) |
| **مواصفة Clay المستقلة** | [`semantic-gap-audit/ClaySpec.lean`](semantic-gap-audit/ClaySpec.lean) |
| **الجسر الدلالي المستقل** | [`semantic-gap-audit/Gap.lean`](semantic-gap-audit/Gap.lean) |
| **التركيب الكامل OpenAI → Clay** | [`semantic-gap-audit/Adapter.lean`](semantic-gap-audit/Adapter.lean) |
| **سجل Comparator + nanoda + نواة Lean** | [`audit-artifacts/logs/comparator-systemd.log`](audit-artifacts/logs/comparator-systemd.log) |
| **رمز خروج البناء الكامل** | [`audit-artifacts/logs/lake-build-global.exit`](audit-artifacts/logs/lake-build-global.exit) |


## من البداية: ما هي مسألة Navier–Stokes؟

معادلات Navier–Stokes هي معادلات رياضية تصف حركة الموائع. وبصورة مبسطة جداً، تصف كيف تتغير كميات مثل السرعة والضغط مع الزمن أثناء حركة المائع.

الجزء الشهير والصعب ليس كتابة المعادلات نفسها. السؤال هو: في ثلاثة أبعاد مكانية، هل تؤدي البيانات الابتدائية الملساء بما يكفي دائماً إلى حل يبقى أملساً لكل الأزمنة المستقبلية، أم يمكن أن تظهر متفردة حقيقية، أي انهيار للحل الأملس؟

هذه واحدة من **مسائل الألفية** التابعة لـ Clay Mathematics Institute. الصياغة الرسمية التي كتبها Charles Fefferman تعرض عدة بدائل مقبولة. التطوير الشكلي لـ OpenAI الذي تتم مراجعته هنا يستهدف بديلي الانهيار **(C)** و **(D)**:

- **(C)** يتعلق بالفضاء كله `ℝ³` وفئة من الحلول ذات طاقة محدودة بشكل موحد؛
- **(D)** يتعلق بالحالة الدورية، أي الطارة ثلاثية الأبعاد `ℝ³/ℤ³`.

لذلك «حل المسألة» هنا لا يعني حساب محاكاة واحدة لمائع، بل إثبات قضية رياضية عامة: توجد بيانات ملساء مقبولة لا يوجد لها الحل العالمي الأملس المطلوب.

## ماذا نشرت OpenAI؟

نشرت OpenAI بناءً رياضياً كبيراً تمت صياغته رسمياً داخل مساعد البرهان Lean. وفي نهاية هذا البناء توجد نظريتان تستهدفان البديلين (C) و(D).

في الورقة الرياضية التقليدية يقرأ الخبراء البرهان. أما **البرهان الشكلي** فيضيف طبقة أخرى: تُكتب كل خطوة منطقية بلغة دقيقة بدرجة تسمح لمدقق صغير بالتحقق منها آلياً. هذا المدقق هو **نواة Lean**.

```text
ورقة رياضية تقليدية
    البشر يراجعون الحجج

برهان شكلي في Lean
    الرياضي يكتب البرهان
          ↓
    Lean يبني كائناً دقيقاً للبرهان
          ↓
    النواة تتحقق من كل تبعية منطقية
```

إذا غابت خطوة لازمة، فلا يمكن بناء النظرية النهائية — إلا إذا وُضع افتراض صريح أو فراغ مثل `sorry`. لذلك لا يكتفي هذا التدقيق بنجاح `lake build`، بل يفحص أيضاً البديهيات التي تعتمد عليها النظريات النهائية ومواضع `sorry` المقصودة.

## ما الذي يضمنه Lean فعلاً؟

إذا قبل Lean برهاناً لقضية شكلية `X`، فمع الثقة في النواة الصغيرة والبديهيات المعلنة نحصل على ضمان قوي جداً بأن كائن البرهان يثبت **X** بالفعل.

لكن يبقى سؤال مختلف:

> **هل X هي فعلاً الترجمة الصحيحة للنص الرياضي الموجود في ملف Clay الرسمي؟**

لا يستطيع مساعد البرهان أن يحسم ذلك بمجرد قراءة اللغة الطبيعية. ولهذا يفصل التدقيق بين ثلاثة اختبارات:

```text
A. هل بنت OpenAI فعلاً برهاناً تقبله النواة؟
B. هل النظرية التي أثبتتها OpenAI هي بالضبط النظرية التي تطلبها Challenge في Comparator؟
C. هل نظرية Comparator تستلزم فعلاً صياغة مستقلة لمسألة Clay؟
```

## السلسلة كاملة بلغة بسيطة

```text
1. البناء الرياضي لـ OpenAI
              ↓
2. النظريات النهائية في Lean
              ↓
3. Comparator يتحقق من النظرية المطلوبة بالضبط
              ↓
4. نواة Lean + المدقق المستقل nanoda يقبلان البرهان
              ↓
5. Gap.lean المستقل يثبت Comparator → ClaySpec
              ↓
6. Adapter.lean يركب كل شيء إلى ClayOptionC و ClayOptionD
```

الملف الأخير يحتوي فعلاً على نظريتي Lean:

```lean
SemanticGapAdapter.openAI_to_ClayOptionC : ClaySpec.ClayOptionC
SemanticGapAdapter.openAI_to_ClayOptionD : ClaySpec.ClayOptionD
```

عندما يُقبل `Adapter.lean` فإن Lean يتحقق من **تركيب السلسلة الشكلية كلها**. إذا كان لنظرية سابقة نوع خاطئ، أو كان الجسر الدلالي في الاتجاه المنطقي الخطأ، أو غابت فرضية لازمة، فلن ينجح فحص النوع النهائي.

## لماذا نحتاج `ClaySpec.lean` مستقلاً؟

سيكون هناك دوران منطقي إذا تركنا كود OpenAI نفسه يحدد معنى صياغة Clay. لذلك يتضمن التدقيق ملفاً مستقلاً من نحو 228 سطراً، `ClaySpec.lean`، مكتوباً انطلاقاً من صياغة Fefferman/Clay ولا يستورد إلا Mathlib.

ثم يجب على `Gap.lean` أن يثبت شكلياً أن صياغة Comparator قوية بما يكفي لتستلزم صياغة Clay المستقلة. هنا تتم معالجة الفروق بين المشتقات الإحداثية ومشتقات Fréchet، والتباعد، والحمل، واللابلاسيان، وتدرج الضغط، وشروط التناقص، والدورية والطاقة.

## ما الذي لا تستطيع الآلة تفويضه بالكامل؟

تبقى حدود بشرية لا يمكن تجنبها:

```text
ملف Fefferman الرسمي
          ↓
     ClaySpec.lean
```

يمكن للنواة فحص كل شيء **بعد** كتابة القضية الشكلية، لكنها لا تستطيع وحدها معرفة ما إذا ترجم الإنسان جملة من الملف ترجمة خاطئة. لذلك يُبقي التدقيق هذه المساحة صغيرة ويوثق اختيارات التفسير صراحة.

## ماذا يعني PASS وماذا لا يعني؟

يعني **PASS** هنا أنه عند الإصدارات المثبتة: تُبنى سلسلة OpenAI، ويقبل Comparator النظريات المقدمة، وتقبل نواة Lean وnanoda البرهان، ويُبنى الجسر المستقل Comparator→Clay، وتُقبل النظريات النهائية OpenAI→`ClayOptionC` / `ClayOptionD` باستخدام البديهيات المسموح بها والمعلنة فقط.

ولا يعني أن Clay Mathematics Institute قد قبل النتيجة رسمياً أو أنهى مراجعته الخاصة أو منح جائزة الألفية.

الفكرة الأهم لغير المبرمج هي: **السلسلة الشكلية التي تحققت منها الآلة قابلة لإعادة التحقق بصورة مستقلة؛ أما ترجمة النص الرياضي الأصلي إلى `ClaySpec.lean` فتبقى مساحة بشرية صغيرة وواضحة تحتاج إلى مراجعة رياضية مستقلة.**

## ما الذي نتحقق منه؟

```text
البناء الرياضي لـ OpenAI
            ↓
       نظريات Lean
            ↓
     ComparatorSolution
            ↓
 Comparator الرسمي + Lean kernel + nanoda
            ↓
   عبارة Comparator الدقيقة
            ↓
     Gap.lean المستقل
            ↓
   ClaySpec.lean المستقل
            ↓
      خياري Clay ‏(C) و(D)
```

الفكرة الأساسية هي فصل سؤالين: **هل البرهان صحيح؟** و **هل العبارة الشكلية المثبتة تطابق فعلًا عبارة Clay الرياضية؟**

يستطيع kernel في Lean أن يضمن أن proof term يثبت بالضبط النوع الشكلي للـ theorem. لكنه لا يستطيع وحده أن يعرف ما إذا كان هذا النوع ترجمة صحيحة لنص رياضي في ملف PDF. لذلك يتضمن هذا التدقيق ملف `ClaySpec.lean` مكتوبًا بصورة مستقلة، وجسرًا شكليًا صغيرًا هو `Gap.lean`.


## تدقيق ثانٍ حاول دحض نتيجة PASS

بعد التدقيق الأول أُجريت مراجعة **خصومية (red-team)** هدفها الصريح البحث عن سبب يجعل نتيجة PASS خاطئة.

وقد وجدت المراجعة بالفعل مشكلات في توثيق/مصدر بعض الأدوات، وتم تصحيحها. ثم أُعيد التحقق الحرج باستخدام أدوات محددة الهوية بوضوح، و**قبل nanoda الحل، وقبلته نواة Lean، وانتهى Comparator بنجاح، وبقي الحكم النهائي لفريق المراجعة `PASS`**.

التفاصيل الكاملة وحدود الثقة المتبقية وملاحظات المصدر موجودة في [`FINAL_RED_TEAM_AUDIT.md`](FINAL_RED_TEAM_AUDIT.md).

## اختر مستوى التحقق

### 5 دقائق — فحص الأدلة المسجلة

هذا **فحص سريع للأدلة** وليس إعادة تشغيل كاملة.

1. افتح `NAVIER_STOKES_AUDIT.md`.
2. افحص سجل Comparator:

```bash
grep -E "nanoda kernel accepts|Lean default kernel accepts|Your solution is okay|Finished with result" \
  audit-artifacts/logs/comparator-systemd.log
cat audit-artifacts/logs/lake-build-global.exit
```

السطور الأساسية المتوقعة هي:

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

كما انتهى بناء المستودع الكامل بـ:

```text
Build completed successfully (11251 jobs).
exit code: 0
```

### 30 دقيقة — إعادة ترجمة السلسلة الدلالية المستقلة

استنسخ commit OpenAI الدقيق بجانب مستودع التدقيق ثم ترجم الملفات الثلاثة الصغيرة:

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

إذا نجحت الأوامر، يكون kernel Lean لديك قد أعاد التحقق من مواصفة Clay المستقلة، ومن جسر Comparator→Clay، ومن التركيب النهائي OpenAI→Clay.

### التحقق الكامل — إعادة إنتاج السلسلة كلها

لأقصى قدر من الاستقلالية: استنسخ commit OpenAI المثبت، احصل على Mathlib cache المثبت، شغّل `lake build` كاملًا، شغّل Comparator الرسمي باستخدام `ComparatorChallenges/NavierStokes.json`، تحقق من export عبر nanoda وLean kernel، ثم ترجم `ClaySpec.lean` و`Gap.lean` و`Adapter.lean`.

الأدلة وبيانات provenance محفوظة في `NAVIER_STOKES_AUDIT.md` و`audit-artifacts/logs/`.

## لماذا يعطي Lean ضمانًا قويًا؟

Lean لا يقبل theorem لأنها «تبدو مقنعة». برنامج صغير موثوق يسمى **kernel** يفحص كائن البرهان مقابل النوع الشكلي الدقيق للـ theorem.

لكن Lean يستطيع ترجمة ملف يحتوي على `sorry`. لذلك **نجاح `lake build` وحده غير كافٍ**.

يفحص هذا التدقيق أيضًا `#print axioms`، ومواقع `sorry` المتبقية، وأن `ComparatorSolution` يشتق theorem المطلوبة من بناء OpenAI، ونجاح Comparator الرسمي، وقبول nanoda المستقل للبرهان المُصدَّر.

مجموعة المسلمات المعلنة للـ theorem النهائية هي بالضبط:

```text
[propext, Classical.choice, Quot.sound]
```

## لماذا Comparator مهم؟

يفصل Comparator بين **Challenge** و **Solution**. الإعداد المثبت يختار فقط theorem الخاصة بـ Navier–Stokes، ويستخدم `NavierStokes.ComparatorSolution`، ويفعّل nanoda، ولا يسمح إلا بالمسلمات الثلاث أعلاه. وهذا يمنع Solution من تغيير العبارة المطلوب إثباتها بصمت.

## لماذا nanoda؟

يتم فحص نفس البرهان المُصدَّر بواسطة تنفيذين مختلفين:

```text
proof export ──→ Lean kernel ──→ accepted
            └──→ nanoda      ──→ accepted
```

## السؤال الحاسم: هل theorem الخاصة بـ Comparator هي فعلًا theorem الخاصة بـ Clay؟

تمت كتابة `semantic-gap-audit/ClaySpec.lean` بصورة مستقلة من النص الرسمي Fefferman/Clay، وهي تستورد Mathlib فقط ولا تستورد برهان OpenAI.

أما `semantic-gap-audit/Gap.lean` فيستورد مباشرة فقط:

```lean
import ClaySpec
import NavierStokes.ComparatorDefinitions
```

ويثبت شكليًا المطابقات غير الحرفية بين الصيغتين: المشتقات الإحداثية ومشتقات Fréchet، التباعد، الحمل، Laplacian، gradient الضغط، المشتق الزمني، الاضمحلال، الدورية والطاقة.

لنقل نتيجة **عدم الوجود** يكون اتجاه المنطق حاسمًا:

```text
بيانات مقبولة في Comparator  →  بيانات مقبولة في Clay
حل Clay                     →  حل Comparator
```

والـ theorem النهائية هي:

```lean
SemanticGap.ComparatorOptionC_to_ClayOptionC :
  ComparatorOptionC → ClayOptionC

SemanticGap.ComparatorOptionD_to_ClayOptionD :
  ComparatorOptionD → ClayOptionD

SemanticGapAdapter.openAI_to_ClayOptionC : ClaySpec.ClayOptionC
SemanticGapAdapter.openAI_to_ClayOptionD : ClaySpec.ClayOptionD
```

## ما الذي ما زال يحتاج إلى حكم بشري؟

تبقى حدود لا يمكن حذفها تمامًا:

```text
النص الرياضي لـ Fefferman  →  ClaySpec.lean
```

يحافظ التدقيق على هذه المساحة صغيرة: `ClaySpec.lean` يتكون من 228 سطرًا. والاختيارات التفسيرية موثقة في `semantic-gap-audit/CLAUSE_COMPARISON.md`.

## ماذا يعني PASS؟

يعني PASS تقنيًا أن theorem المقبولة من Lean وComparator الرسمي وnanoda عند commit OpenAI المثبت تستلزم الخيارين (C) و(D) في مواصفة Lean مستقلة للعبارة ذات الصلة من Fefferman/Clay، ضمن حدود التفسير البشري المعلنة صراحة.

ولا يعني ذلك أن Clay Mathematics Institute قد قبل النتيجة رسميًا أو منح Millennium Prize.

## الملفات التي يُنصح بقراءتها أولًا

1. `NAVIER_STOKES_AUDIT.md`
2. `semantic-gap-audit/CLAUSE_COMPARISON.md`
3. `semantic-gap-audit/ClaySpec.lean`
4. `semantic-gap-audit/Gap.lean`
5. `audit-artifacts/logs/comparator-systemd.log`

## الـ baseline المثبت

```text
OpenAI commit: 8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538
Lean:          v4.34.0-rc2
Lean commit:   6a10ac8c22beadecabdbb0919c2b50214762f91d
Mathlib:       85e3a25e006c35636f0e53b0e9296caca2685bc0
Comparator:    19e111e2141cf333c7daff0f64c5f24acc91dd2e
```

---

## قاموس مبسط للمبتدئين

- **Theorem / نظرية** — قضية رياضية مع برهانها.
- **Lean** — مساعد برهان لكتابة الرياضيات بصيغة قابلة للتحقق آلياً.
- **Kernel / النواة** — الجزء الصغير الموثوق الذي يتحقق من كائنات البرهان.
- **Build / compilation** — معالجة الملفات الشكلية والتحقق منها؛ قد ينجح ملف يحتوي `sorry` لذلك تُفحص البديهيات أيضاً.
- **`sorry`** — فراغ صريح مكان برهان غير موجود بعد.
- **Axiom / بديهية** — افتراض يستخدم من دون إثباته داخل التطوير.
- **Comparator** — نظام خارجي يطابق Challenge وSolution والبديهيات المسموح بها.
- **nanoda** — مدقق ثانٍ مستقل للبرهان المصدّر من Lean.
- **Commit** — لقطة دقيقة من مستودع Git.
- **SHA-256** — بصمة رقمية للملف.
- **`ClaySpec.lean`** — الصياغة الشكلية المستقلة لمسألة Clay/Fefferman.
- **`Gap.lean`** — البرهان الشكلي Comparator → ClaySpec المستقلة.
- **`Adapter.lean`** — التركيب النهائي مع نظريات OpenAI.

## الترخيص والاستشهاد

يخضع كود Lean/المصدر الأصلي المنشأ خصيصًا لهذا التدقيق إلى
[Apache License 2.0](LICENSES/Apache-2.0.txt). وتخضع التقارير والوثائق
والترجمات الأصلية للتدقيق إلى
[Creative Commons Attribution 4.0 International](LICENSES/CC-BY-4.0.txt)
(CC BY 4.0).

يُسمح بإعادة الاستخدام والتعديل وإعادة التوزيع والاستخدام التجاري وفقًا
للترخيص المنطبق، مع وجوب نسب العمل إلى صاحبه. إذا استخدم عمل أكاديمي أو تقني
هذا التدقيق أو ناقشه أو عدّله أو اعتمد ماديًا على صيغته الشكلية أو نتائجه،
فيرجى الاستشهاد بهذا المستودع باستخدام [CITATION.cff](CITATION.cff). لا يحل
الاستشهاد بهذا التدقيق محل الاستشهاد أو النسب المناسب لعمل OpenAI الأصلي أو
لأي مصادر أخرى تابعة لأطراف ثالثة.

> Francesco Antonio De Luca (2026). “Independent Verification of OpenAI's
> Navier–Stokes Formal Proof.” Version 1.0.1. GitHub repository.
> <https://github.com/francescoantoniodeluca/navier-stokes-formal-audit>

تظل مواد الأطراف الثالثة خاضعة لحقوقها وتراخيصها الأصلية. راجع
[THIRD_PARTY.md](THIRD_PARTY.md) و[LICENSE.md](LICENSE.md).
