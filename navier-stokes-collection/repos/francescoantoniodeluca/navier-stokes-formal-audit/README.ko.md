[English](README.md) · [Français](README.fr.md) · [Italiano](README.it.md) · [中文](README.zh-CN.md) · [العربية](README.ar.md) · [Русский](README.ru.md) · [Deutsch](README.de.md) · [Español](README.es.md) · [한국어](README.ko.md) · [日本語](README.ja.md) · [Português](README.pt.md)


<p align="center">
  <a href="https://openai.com/index/navier-stokes-solution/">
    <img src="https://images.ctfassets.net/kftzwdyauwt9/75EbpsuBOy5LbUgCppWXD1/88da8c19dcf76d6f4f8fd7485dcb6346/navier-stokes-light-master.png?w=1920&q=80&fm=webp" alt="OpenAI Navier–Stokes vortex visualization" width="920">
  </a>
</p>

<p align="center"><em>OpenAI의 Navier–Stokes 발표에 사용된 소용돌이 메커니즘 시각화. <a href="https://openai.com/index/navier-stokes-solution/">OpenAI source</a>.</em></p>

# 비전공자를 위한 OpenAI Navier–Stokes 형식화 결과 검증 가이드

> **프로그래밍, Lean, 고급 유체역학을 몰라도 여기서 무엇을 검증하는지 이해할 수 있습니다.** 이 문서는 문제 자체부터 설명한 뒤 5분 증거 확인, 약 30분 핵심 재검증, 전체 재현의 세 경로를 제공합니다.

## 감사한 업스트림 증명

- 공식 저장소: [`openai/NavierStokesAndEuler`](https://github.com/openai/NavierStokesAndEuler)
- 감사한 정확한 commit: [`8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538`](https://github.com/openai/NavierStokesAndEuler/commit/8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538)
- OpenAI 공식 페이지: [On the Navier–Stokes Millennium Prize Problem](https://openai.com/index/navier-stokes-solution/)

이 저장소는 위의 정확한 commit에 있는 OpenAI 형식 증명을 독립적으로 감사한 것이며 OpenAI 공식 저장소가 아닙니다.


## 🔎 결과를 빠르게 검증하기

가장 중요한 증거부터 확인하고 싶다면 다음 파일에서 시작하세요:

| | File |
|---|---|
| **최종 적대적 감사** | [`FINAL_RED_TEAM_AUDIT.md`](FINAL_RED_TEAM_AUDIT.md) |
| **전체 기술 감사** | [`NAVIER_STOKES_AUDIT.md`](NAVIER_STOKES_AUDIT.md) |
| **Clay ↔ Comparator 조항별 비교** | [`semantic-gap-audit/CLAUSE_COMPARISON.md`](semantic-gap-audit/CLAUSE_COMPARISON.md) |
| **독립 Clay 명세** | [`semantic-gap-audit/ClaySpec.lean`](semantic-gap-audit/ClaySpec.lean) |
| **독립 의미론 브리지** | [`semantic-gap-audit/Gap.lean`](semantic-gap-audit/Gap.lean) |
| **OpenAI → Clay 종단 간 합성** | [`semantic-gap-audit/Adapter.lean`](semantic-gap-audit/Adapter.lean) |
| **Comparator + nanoda + Lean 커널 로그** | [`audit-artifacts/logs/comparator-systemd.log`](audit-artifacts/logs/comparator-systemd.log) |
| **전체 저장소 빌드 종료 코드** | [`audit-artifacts/logs/lake-build-global.exit`](audit-artifacts/logs/lake-build-global.exit) |


## 처음부터: Navier–Stokes 문제란 무엇인가?

Navier–Stokes 방정식은 유체의 움직임을 기술하는 수학 방정식입니다. 아주 거칠게 말하면 유체의 속도와 압력 같은 양이 시간에 따라 어떻게 변하는지를 설명합니다.

유명한 난점은 방정식을 쓰는 것이 아닙니다. 3차원에서 충분히 매끄러운 초기 데이터가 항상 미래의 모든 시간 동안 매끄러운 해를 만드는지, 아니면 진짜 특이점, 즉 매끄러운 해의 breakdown이 발생할 수 있는지를 묻습니다.

이 문제는 Clay Mathematics Institute의 **밀레니엄 문제** 중 하나입니다. Charles Fefferman의 공식 문제 설명에는 여러 허용 가능한 대안이 있으며, 여기서 감사하는 OpenAI 형식화는 breakdown 대안 **(C)** 와 **(D)** 를 목표로 합니다.

- **(C)** 는 전체 공간 `ℝ³`과 에너지가 균일하게 제한된 해의 클래스에 관한 것입니다.
- **(D)** 는 주기적 3차원 토러스 `ℝ³/ℤ³`에 관한 것입니다.

따라서 여기서 “문제를 해결한다”는 것은 특정 유체 시뮬레이션 하나를 계산하는 것이 아닙니다. 조건을 만족하는 매끄러운 데이터 중 요구되는 전역 매끄러운 해가 존재하지 않는 경우가 있음을 일반 정리로 증명하는 것입니다.

## OpenAI는 무엇을 공개했나?

OpenAI는 Lean 증명 보조기 안에서 매우 큰 수학적 구성을 형식화했습니다. 그 끝에는 Clay (C), (D)를 확립하려는 두 theorem이 있습니다.

일반 수학 논문에서는 인간 전문가가 증명을 읽습니다. **형식 증명**은 여기에 한 층을 더합니다. 모든 논리적 단계를 기계가 검사할 수 있을 정도로 정밀한 언어로 작성하고, 작은 검사기가 그것을 확인합니다. 이 검사기가 **Lean kernel**입니다.

```text
일반 수학 논문
    사람이 논증을 검토

Lean 형식 증명
    수학자가 증명을 작성
          ↓
    Lean이 정밀한 proof object 생성
          ↓
    kernel이 모든 논리적 의존성을 검사
```

필수 단계가 빠지면 최종 theorem을 만들 수 없습니다. 단, `sorry` 같은 명시적 빈칸을 사용하면 파일이 build될 수 있으므로, 이 감사는 단순한 `lake build` 성공뿐 아니라 최종 theorem의 실제 공리 의존성과 의도적인 `sorry`의 위치도 검사합니다.

## Lean이 실제로 보장하는 것은 무엇인가?

Lean이 형식 명제 `X`의 증명을 받아들이면, 작은 신뢰 kernel과 명시된 공리를 전제로 그 proof object가 실제로 **X**를 증명한다는 매우 강한 보장을 얻습니다.

하지만 별개의 질문이 남습니다.

> **X가 Clay 공식 PDF의 수학적 문장을 올바르게 형식화한 것인가?**

증명 보조기는 자연어 수학 문장을 스스로 이해해 이 문제를 해결할 수 없습니다. 그래서 감사는 세 검사를 분리합니다.

```text
A. OpenAI가 정말 kernel이 받아들이는 증명을 만들었는가?
B. OpenAI theorem이 Comparator Challenge가 요구한 theorem과 정확히 같은가?
C. Comparator theorem이 독립적으로 작성된 Clay 형식 명제를 실제로 함의하는가?
```

## 전체 체인을 쉬운 말로 보면

```text
1. OpenAI의 수학적 구성
              ↓
2. 최종 Lean theorem
              ↓
3. Comparator가 요구 theorem의 정확한 일치를 확인
              ↓
4. Lean kernel + 독립 nanoda checker가 증명을 수락
              ↓
5. 독립 Gap.lean이 Comparator → ClaySpec 증명
              ↓
6. Adapter.lean이 모두를 ClayOptionC / ClayOptionD로 합성
```

마지막 파일에는 실제 Lean theorem이 있습니다.

```lean
SemanticGapAdapter.openAI_to_ClayOptionC : ClaySpec.ClayOptionC
SemanticGapAdapter.openAI_to_ClayOptionD : ClaySpec.ClayOptionD
```

`Adapter.lean`이 받아들여지면 Lean은 **전체 형식적 인과 체인의 합성**을 검사합니다. 앞선 theorem의 타입이 틀리거나, 의미 bridge의 방향이 논리적으로 잘못되거나, 필요한 전제가 빠지면 마지막 proof term은 타입 검사를 통과하지 못합니다.

## 왜 독립 `ClaySpec.lean`이 필요한가?

OpenAI의 자체 코드가 Clay statement의 의미까지 정의하게 하면 순환 검증이 됩니다. 그래서 이 감사에서는 Fefferman/Clay 공식 statement를 바탕으로 약 228줄의 독립 `ClaySpec.lean`을 작성하고 Mathlib만 import합니다.

그 다음 `Gap.lean`은 Comparator 정식화가 이 독립 Clay 정식화를 함의함을 형식적으로 증명합니다. 좌표 미분과 Fréchet 미분, 발산, 대류항, Laplacian, 압력 gradient, 감쇠, 주기성, 에너지의 차이가 여기서 실제로 연결됩니다.

## 기계에 완전히 맡길 수 없는 것은 무엇인가?

피할 수 없는 인간 경계가 하나 있습니다.

```text
Fefferman 공식 PDF
          ↓
     ClaySpec.lean
```

kernel은 형식 statement가 작성된 **이후**의 모든 것을 검사할 수 있지만, PDF의 문장을 사람이 잘못 번역했는지는 스스로 판단할 수 없습니다. 그래서 이 영역을 작게 유지하고 해석 선택을 명시적으로 기록합니다.

## PASS의 의미와 의미하지 않는 것

여기서 **PASS**는 고정된 버전에서 OpenAI 증명 체인이 build되고, Comparator가 제출 theorem을 수락하며, Lean kernel과 nanoda가 증명을 수락하고, 독립 Comparator→Clay bridge가 컴파일되며, 최종 OpenAI→`ClayOptionC` / `ClayOptionD` theorem이 보고된 허용 공리만으로 받아들여졌음을 뜻합니다.

Clay Mathematics Institute가 결과를 공식 인정했거나 자체 검토를 완료했거나 Millennium Prize를 수여했다는 뜻은 아닙니다.

비전공자가 기억할 핵심은 이것입니다. **기계가 검증한 형식 체인은 독립적으로 재현할 수 있지만, 원래 수학 문장을 `ClaySpec.lean`으로 옮긴 부분은 인간 수학자의 독립 검토가 필요한 작고 명시적인 경계로 남습니다.**

## 무엇을 검증하나요?

```text
OpenAI의 수학적 구성
            ↓
       Lean theorem
            ↓
     ComparatorSolution
            ↓
 공식 Comparator + Lean kernel + nanoda
            ↓
   정확한 Comparator 명제
            ↓
      독립 Gap.lean
            ↓
    독립 ClaySpec.lean
            ↓
      Clay 선택지 (C), (D)
```

핵심은 두 질문을 분리하는 것입니다. **증명 자체가 올바른가?** 그리고 **증명된 형식 명제가 실제 Clay 명제와 맞는가?**

Lean kernel은 proof term이 정확한 형식 타입의 theorem을 증명한다는 것을 보장할 수 있습니다. 하지만 그 타입이 PDF의 수학 문장을 올바르게 옮긴 것인지는 kernel만으로 판단할 수 없습니다. 그래서 이 감사에는 독립적으로 작성된 `ClaySpec.lean`과 작은 형식적 연결 파일 `Gap.lean`이 포함됩니다.


## 두 번째 감사는 PASS를 반증하려고 시도했습니다

첫 감사 이후 PASS가 잘못되었을 가능성을 적극적으로 찾는 것을 목표로 한 **적대적 red-team 검토**가 수행되었습니다.

이 검토는 실제로 도구 문서/출처 기록 문제를 찾아 수정했습니다. 그런 다음 명확히 식별된 도구로 핵심 검증을 다시 실행했고, **nanoda가 해답을 받아들였고 Lean 커널도 받아들였으며 Comparator가 성공적으로 종료되었고 최종 red-team 판정은 여전히 `PASS`였습니다**.

세부 사항, 남아 있는 신뢰 경계 및 provenance 기록은 [`FINAL_RED_TEAM_AUDIT.md`](FINAL_RED_TEAM_AUDIT.md)에 있습니다.

## 검증 수준 선택

### 5분 — 기록된 증거 확인

이는 **빠른 증거 확인**이며 전체 재현은 아닙니다.

1. `NAVIER_STOKES_AUDIT.md`를 엽니다.
2. Comparator 로그를 확인합니다:

```bash
grep -E "nanoda kernel accepts|Lean default kernel accepts|Your solution is okay|Finished with result" \
  audit-artifacts/logs/comparator-systemd.log
cat audit-artifacts/logs/lake-build-global.exit
```

핵심적으로 기대되는 줄은 다음과 같습니다:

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

전체 저장소 build도 다음과 같이 끝났습니다:

```text
Build completed successfully (11251 jobs).
exit code: 0
```

### 30분 — 독립 의미론 체인 재컴파일

정확한 OpenAI commit을 이 감사 저장소 옆에 clone하고 세 개의 작은 파일을 컴파일합니다:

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

성공하면 여러분의 Lean kernel이 독립 Clay 명세, Comparator→Clay bridge, 최종 OpenAI→Clay 조합을 다시 확인한 것입니다.

### 전체 검증 — 전체 체인 재현

최대한 독립적으로 확인하려면 고정 OpenAI commit을 clone하고, 고정 Mathlib cache를 받고, 전체 `lake build`를 수행하고, `ComparatorChallenges/NavierStokes.json`으로 공식 Comparator를 실행하고, nanoda와 Lean kernel로 export를 검사한 뒤 `ClaySpec.lean`, `Gap.lean`, `Adapter.lean`을 컴파일합니다.

기록된 증거와 provenance는 `NAVIER_STOKES_AUDIT.md`와 `audit-artifacts/logs/`에 있습니다.

## Lean이 강한 보장을 제공하는 이유

Lean은 증명이 “그럴듯해 보이기” 때문에 theorem을 받아들이지 않습니다. 작은 신뢰 프로그램인 **kernel**이 증명 객체를 theorem의 정확한 형식 타입과 대조합니다.

하지만 Lean은 `sorry`가 들어 있는 파일도 컴파일할 수 있습니다. 따라서 **“`lake build`가 성공했다”만으로는 충분하지 않습니다**.

이 감사는 `#print axioms`, 남아 있는 `sorry`의 위치, `ComparatorSolution`이 OpenAI 구성에서 목표 theorem을 실제로 도출하는지, 공식 Comparator 성공 여부, nanoda의 독립 검증까지 확인합니다.

최종 theorem의 공리 의존성은 정확히 다음과 같습니다:

```text
[propext, Classical.choice, Quot.sound]
```

## Comparator가 중요한 이유

Comparator는 **Challenge**와 **Solution**을 분리합니다. 고정 설정은 정확히 두 Navier–Stokes theorem을 선택하고 `NavierStokes.ComparatorSolution`을 사용하며 nanoda를 활성화하고 위 세 공리만 허용합니다. 따라서 solution이 증명해야 할 명제를 몰래 바꾸기 어렵습니다.

## nanoda가 중요한 이유

같은 export proof를 두 구현이 검사합니다:

```text
proof export ──→ Lean kernel ──→ accepted
            └──→ nanoda      ──→ accepted
```

## 결정적 질문: Comparator theorem은 정말 Clay theorem인가?

`semantic-gap-audit/ClaySpec.lean`은 공식 Fefferman/Clay 문서에서 독립적으로 작성되었고 Mathlib만 import합니다. OpenAI의 증명은 import하지 않습니다.

`semantic-gap-audit/Gap.lean`이 직접 import하는 것은 다음뿐입니다:

```lean
import ClaySpec
import NavierStokes.ComparatorDefinitions
```

그리고 좌표 미분과 Fréchet 미분, 발산, 대류항, Laplacian, 압력 gradient, 시간 미분, 감쇠, 주기성, 에너지 조건의 대응을 형식적으로 증명합니다.

**비존재**를 전달하려면 방향이 중요합니다:

```text
Comparator 허용 데이터  →  Clay 허용 데이터
Clay 해                  →  Comparator 해
```

최종 theorem은 다음과 같습니다:

```lean
SemanticGap.ComparatorOptionC_to_ClayOptionC :
  ComparatorOptionC → ClayOptionC

SemanticGap.ComparatorOptionD_to_ClayOptionD :
  ComparatorOptionD → ClayOptionD

SemanticGapAdapter.openAI_to_ClayOptionC : ClaySpec.ClayOptionC
SemanticGapAdapter.openAI_to_ClayOptionD : ClaySpec.ClayOptionD
```

## 무엇이 여전히 사람의 판단을 필요로 하나요?

피할 수 없는 경계가 하나 있습니다:

```text
Fefferman의 수학 문장  →  ClaySpec.lean
```

이 감사는 그 검토 범위를 작게 유지합니다. `ClaySpec.lean`은 228줄입니다. 주요 해석 선택은 `semantic-gap-audit/CLAUSE_COMPARISON.md`에 명시되어 있습니다.

## PASS의 의미

기술적 PASS는 고정 OpenAI commit에서 Lean, 공식 Comparator, nanoda가 받아들인 theorem이, 독립적으로 작성된 관련 Fefferman/Clay Lean 명세의 (C), (D)를 명시된 인간 해석 경계 아래에서 함의한다는 뜻입니다.

이는 Clay Mathematics Institute가 공식적으로 결과를 승인했거나 Millennium Prize를 수여했다는 뜻이 아닙니다.

## 먼저 읽을 파일

1. `NAVIER_STOKES_AUDIT.md`
2. `semantic-gap-audit/CLAUSE_COMPARISON.md`
3. `semantic-gap-audit/ClaySpec.lean`
4. `semantic-gap-audit/Gap.lean`
5. `audit-artifacts/logs/comparator-systemd.log`

## 고정 baseline

```text
OpenAI commit: 8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538
Lean:          v4.34.0-rc2
Lean commit:   6a10ac8c22beadecabdbb0919c2b50214762f91d
Mathlib:       85e3a25e006c35636f0e53b0e9296caca2685bc0
Comparator:    19e111e2141cf333c7daff0f64c5f24acc91dd2e
```

---

## 초보자 용어집

- **Theorem / 정리** — 수학적 명제와 그 증명.
- **Lean** — 기계가 검증할 수 있는 형태로 수학을 작성하는 증명 보조기.
- **Kernel** — proof object를 최종 검사하는 Lean의 작은 신뢰 핵심.
- **Build / 컴파일** — Lean이 형식 파일을 처리하고 검사하는 과정. `sorry`가 있어도 build될 수 있어 공리 의존성도 확인한다.
- **`sorry`** — 아직 없는 증명을 표시하는 명시적 빈칸.
- **Axiom / 공리** — 개발 내부에서 다시 증명하지 않고 사용하는 전제.
- **Comparator** — Challenge, Solution, 허용 공리를 외부에서 검사하는 시스템.
- **nanoda** — export된 Lean 증명을 별도 구현으로 다시 검사하는 checker.
- **Commit** — Git 저장소의 정확한 스냅샷.
- **SHA-256** — 파일의 디지털 지문.
- **`ClaySpec.lean`** — Clay/Fefferman statement의 독립 형식화.
- **`Gap.lean`** — Comparator → 독립 ClaySpec의 형식 증명.
- **`Adapter.lean`** — OpenAI theorem과 독립 bridge의 최종 합성.

## 라이선스 및 인용

본 감사를 위해 특별히 작성된 원본 Lean/소스 코드는
[Apache License 2.0](LICENSES/Apache-2.0.txt)에 따라 제공됩니다. 본 감사의
원본 보고서, 문서 및 번역은
[Creative Commons Attribution 4.0 International](LICENSES/CC-BY-4.0.txt)
(CC BY 4.0)에 따라 제공됩니다.

해당 라이선스에 따라 재사용, 수정, 재배포 및 상업적 이용이 허용되며,
저작자 표시가 필요합니다. 학술 또는 기술 작업에서 본 감사, 형식화 또는 검증
결과를 사용·논의·각색하거나 실질적으로 의존하는 경우
[CITATION.cff](CITATION.cff)에 따라 이 저장소를 인용해 주십시오. 본 감사의
인용은 OpenAI의 업스트림 작업이나 다른 제3자 출처에 대한 적절한 인용 또는
저작자 표시를 대신하지 않습니다.

> Francesco Antonio De Luca (2026). “Independent Verification of OpenAI's
> Navier–Stokes Formal Proof.” Version 1.0.1. GitHub repository.
> <https://github.com/francescoantoniodeluca/navier-stokes-formal-audit>

제3자 자료에는 원래의 권리와 라이선스가 적용됩니다.
[THIRD_PARTY.md](THIRD_PARTY.md) 및 [LICENSE.md](LICENSE.md)를 참조하십시오.
