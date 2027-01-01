[English](README.md) · [Français](README.fr.md) · [Italiano](README.it.md) · [中文](README.zh-CN.md) · [العربية](README.ar.md) · [Русский](README.ru.md) · [Deutsch](README.de.md) · [Español](README.es.md) · [한국어](README.ko.md) · [日本語](README.ja.md) · [Português](README.pt.md)


<p align="center">
  <a href="https://openai.com/index/navier-stokes-solution/">
    <img src="https://images.ctfassets.net/kftzwdyauwt9/75EbpsuBOy5LbUgCppWXD1/88da8c19dcf76d6f4f8fd7485dcb6346/navier-stokes-light-master.png?w=1920&q=80&fm=webp" alt="OpenAI Navier–Stokes vortex visualization" width="920">
  </a>
</p>

<p align="center"><em>OpenAI の Navier–Stokes 発表で示された渦メカニズムの可視化。 <a href="https://openai.com/index/navier-stokes-solution/">OpenAI source</a>.</em></p>

# プログラミング未経験者のための OpenAI Navier–Stokes 形式化結果の検証ガイド

> **プログラミング、Lean、高度な流体力学を知らなくても、この監査が何を確認しているかは理解できます。** このページは問題そのものから説明し、その後に「5分で証拠を見る」「約30分で機械に再確認させる」「完全再現」の3段階を示します。

## 監査対象の upstream 証明

- 公式リポジトリ：[`openai/NavierStokesAndEuler`](https://github.com/openai/NavierStokesAndEuler)
- 監査した正確な commit：[`8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538`](https://github.com/openai/NavierStokesAndEuler/commit/8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538)
- OpenAI 公式ページ：[On the Navier–Stokes Millennium Prize Problem](https://openai.com/index/navier-stokes-solution/)

このリポジトリは、上記の正確な commit にある OpenAI の形式証明を独立に監査したものであり、OpenAI の公式リポジトリではありません。


## 🔎 結果をすばやく検証する

まず最も重要な証拠だけを確認したい場合は、次のファイルから始めてください：

| | File |
|---|---|
| **最終 adversarial audit** | [`FINAL_RED_TEAM_AUDIT.md`](FINAL_RED_TEAM_AUDIT.md) |
| **完全な技術監査** | [`NAVIER_STOKES_AUDIT.md`](NAVIER_STOKES_AUDIT.md) |
| **Clay ↔ Comparator 条項ごとの比較** | [`semantic-gap-audit/CLAUSE_COMPARISON.md`](semantic-gap-audit/CLAUSE_COMPARISON.md) |
| **独立した Clay 仕様** | [`semantic-gap-audit/ClaySpec.lean`](semantic-gap-audit/ClaySpec.lean) |
| **独立した意味論ブリッジ** | [`semantic-gap-audit/Gap.lean`](semantic-gap-audit/Gap.lean) |
| **OpenAI → Clay のエンドツーエンド合成** | [`semantic-gap-audit/Adapter.lean`](semantic-gap-audit/Adapter.lean) |
| **Comparator + nanoda + Lean kernel ログ** | [`audit-artifacts/logs/comparator-systemd.log`](audit-artifacts/logs/comparator-systemd.log) |
| **全体ビルドの終了コード** | [`audit-artifacts/logs/lake-build-global.exit`](audit-artifacts/logs/lake-build-global.exit) |


## まず最初から：Navier–Stokes 問題とは何か？

Navier–Stokes 方程式は、流体の運動を記述する数学方程式です。非常に大まかには、流体の速度や圧力が時間とともにどう変化するかを表します。

有名な未解決部分は方程式を書くことではありません。三次元空間で、十分に滑らかな初期データから始めたとき、解が未来永劫滑らかであり続けるのか、それとも本物の特異点、つまり滑らかな解の breakdown が起こり得るのか、という問題です。

これは Clay Mathematics Institute の **Millennium Prize Problems** の一つです。Charles Fefferman による公式問題文には複数の許容される選択肢があります。ここで監査する OpenAI の形式化は、そのうち breakdown 側の **(C)** と **(D)** を対象とします。

- **(C)** は全空間 `ℝ³` と一様に有界なエネルギーを持つ解のクラスに関するものです。
- **(D)** は周期的な三次元トーラス `ℝ³/ℤ³` に関するものです。

したがって、ここでいう「問題を解く」とは一つの流体シミュレーションを計算することではありません。条件を満たす滑らかなデータで、要求された大域的滑らか解が存在しないことを一般定理として証明することです。

## OpenAI は何を公開したのか？

OpenAI は、Lean という証明支援系の中で大規模な数学的構成を形式化しました。その最後に Clay の (C) と (D) を証明することを意図した2つの theorem があります。

通常の数学論文では人間の専門家が証明を読みます。**形式証明**ではさらに、各論理ステップを機械が確認できるほど厳密な言語に変換します。その最終チェックを行う小さなプログラムが **Lean kernel** です。

```text
通常の数学論文
    人間が論証を確認する

Lean の形式証明
    数学者が証明を書く
          ↓
    Lean が厳密な proof object を作る
          ↓
    kernel が論理的依存関係を検査する
```

必要なステップが欠けていれば、最終 theorem は構築できません。ただし `sorry` のような明示的な穴を使えばファイル自体は通る場合があります。そのため本監査は `lake build` の成功だけでなく、最終 theorem が依存する公理と、意図的な `sorry` の位置も確認します。

## Lean は何を保証できるのか？

Lean が形式命題 `X` の証明を受理したなら、小さな信頼部分である kernel と明示された公理を前提として、その proof object が本当に **X** を証明しているという非常に強い保証が得られます。

しかし別の問題があります。

> **X は Clay の公式 PDF に書かれた数学的主張の正しい形式化なのか？**

証明支援系は自然言語の数学文章を自動的に意味理解して判断できません。そこで本監査は3つを分離します。

```text
A. OpenAI は本当に kernel に受理される証明を作ったか？
B. OpenAI が証明した theorem は Comparator Challenge が要求したものと完全に同じか？
C. Comparator theorem は独立に書かれた Clay の形式化を本当に含意するか？
```

## 全体の鎖を普通の言葉で見る

```text
1. OpenAI の数学的構成
              ↓
2. 最終 Lean theorem
              ↓
3. Comparator が要求 theorem の一致を確認
              ↓
4. Lean kernel + 独立 checker nanoda が証明を受理
              ↓
5. 独立 Gap.lean が Comparator → ClaySpec を証明
              ↓
6. Adapter.lean がすべてを ClayOptionC / ClayOptionD に合成
```

最後のファイルには実際に次の Lean theorem があります。

```lean
SemanticGapAdapter.openAI_to_ClayOptionC : ClaySpec.ClayOptionC
SemanticGapAdapter.openAI_to_ClayOptionD : ClaySpec.ClayOptionD
```

`Adapter.lean` が受理されるとき、Lean は**形式的な因果鎖全体の合成**を検査しています。途中の theorem の型が間違っていたり、意味の橋が論理的に逆向きだったり、必要な仮定が欠けていれば、最終 proof term は型検査を通りません。

## なぜ独立した `ClaySpec.lean` が必要なのか？

OpenAI 自身のコードに Clay statement の意味まで決めさせると循環になります。そこで本監査では Fefferman/Clay の公式文から独立に約228行の `ClaySpec.lean` を作り、Mathlib だけを import しています。

その後 `Gap.lean` が Comparator の定式化からこの独立 Clay 定式化が導けることを形式的に証明します。座標微分と Fréchet 微分、発散、対流項、Laplacian、圧力勾配、減衰、周期性、エネルギーなどの違いはここで実際に橋渡しされます。

## 機械だけでは消せない部分

避けられない人間の境界があります。

```text
Fefferman 公式 PDF
          ↓
     ClaySpec.lean
```

kernel は形式 statement が書かれた**後**のすべてを確認できますが、PDF の一文を人間が誤訳したかどうかまでは自動判定できません。そのためこの境界を小さく保ち、解釈上の選択を明示しています。

## PASS が意味すること／意味しないこと

ここでの **PASS** は、固定されたバージョンにおいて OpenAI の証明鎖が build され、Comparator が提出 theorem を受理し、Lean kernel と nanoda が証明を受理し、独立 Comparator→Clay bridge がコンパイルされ、最終 OpenAI→`ClayOptionC` / `ClayOptionD` theorem が報告された許可公理だけで受理されたことを意味します。

これは Clay Mathematics Institute が公式に結果を認定した、独自審査を完了した、あるいは Millennium Prize を授与したという意味ではありません。

非プログラマにとって最も重要なのは、**機械検証された形式的な鎖は独立に再現できる一方、元の数学文章から `ClaySpec.lean` への翻訳は人間による独立数学レビューが必要な小さな境界として残る**という点です。

## 何を検証するのか？

```text
OpenAI の数学的構成
            ↓
       Lean theorem
            ↓
     ComparatorSolution
            ↓
 公式 Comparator + Lean kernel + nanoda
            ↓
   正確な Comparator statement
            ↓
     独立な Gap.lean
            ↓
   独立な ClaySpec.lean
            ↓
      Clay の選択肢 (C) と (D)
```

重要なのは、二つの問いを分けることです。**証明そのものは正しいか？** そして **証明された形式命題は本当に Clay の数学的命題に対応しているか？**

Lean の kernel は、proof term が正確な形式型を証明していることを保証できます。しかし、その型が PDF の数学文章を正しく翻訳したものかどうかは、kernel 単独では判断できません。そのため、この監査には独立に書かれた `ClaySpec.lean` と、小さな形式的橋 `Gap.lean` が含まれます。


## 2回目の監査は PASS を反証しようとした

最初の監査後、PASS が誤っている理由を積極的に探すことを目的とした **adversarial red-team review** が実施されました。

このレビューでは実際にツールの文書化／provenance に関する問題が見つかり、修正されました。その後、明示的に識別したツールで重要な検証を再実行し、**nanoda が解答を受理し、Lean kernel が受理し、Comparator が成功終了し、最終 red-team verdict は `PASS` のままでした**。

詳細、残る trust boundary、provenance の注記は [`FINAL_RED_TEAM_AUDIT.md`](FINAL_RED_TEAM_AUDIT.md) にあります。

## 検証レベルを選ぶ

### 5 分 — 記録済み証拠を確認

これは**短時間の証拠確認**であり、完全な再実行ではありません。

1. `NAVIER_STOKES_AUDIT.md` を開く。
2. Comparator ログを確認する：

```bash
grep -E "nanoda kernel accepts|Lean default kernel accepts|Your solution is okay|Finished with result" \
  audit-artifacts/logs/comparator-systemd.log
cat audit-artifacts/logs/lake-build-global.exit
```

重要な期待行は次のとおりです：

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

リポジトリ全体の build も次で完了しています：

```text
Build completed successfully (11251 jobs).
exit code: 0
```

### 30 分 — 独立な意味論チェーンを再コンパイル

正確な OpenAI commit をこの監査リポジトリの隣に clone し、三つの小さなファイルをコンパイルします：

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

成功すれば、あなた自身の Lean kernel が独立 Clay 仕様、Comparator→Clay の橋、最終 OpenAI→Clay 合成を再確認したことになります。

### 完全検証 — 全チェーンを再現

最大限の独立性を求める場合、固定 OpenAI commit を clone し、固定 Mathlib cache を取得し、完全な `lake build` を実行し、`ComparatorChallenges/NavierStokes.json` で公式 Comparator を走らせ、nanoda と Lean kernel で export を検証し、最後に `ClaySpec.lean`、`Gap.lean`、`Adapter.lean` をコンパイルします。

記録された証拠と provenance は `NAVIER_STOKES_AUDIT.md` と `audit-artifacts/logs/` にあります。

## Lean の保証が強い理由

Lean は証明が「もっともらしく見える」から受理するのではありません。小さな信頼対象プログラムである **kernel** が、証明オブジェクトと theorem の正確な形式型を照合します。

ただし Lean は `sorry` を含むファイルもコンパイルできます。したがって、**「`lake build` が成功した」だけでは不十分**です。

この監査では `#print axioms`、残っている `sorry` の位置、`ComparatorSolution` が OpenAI の構成から theorem を導いていること、公式 Comparator の成功、nanoda による独立検証も確認します。

最終 theorem の公理依存は正確に次です：

```text
[propext, Classical.choice, Quot.sound]
```

## Comparator が重要な理由

Comparator は **Challenge** と **Solution** を分離します。固定設定は二つの Navier–Stokes theorem だけを選び、`NavierStokes.ComparatorSolution` を使用し、nanoda を有効化し、上記三公理だけを許可します。これにより Solution が証明対象を黙って変更することを防ぎます。

## nanoda が重要な理由

同じ export 済み証明を二つの実装で検証します：

```text
proof export ──→ Lean kernel ──→ accepted
            └──→ nanoda      ──→ accepted
```

## 決定的な問い：Comparator theorem は本当に Clay theorem なのか？

`semantic-gap-audit/ClaySpec.lean` は公式 Fefferman/Clay 文書から独立に書かれ、Mathlib だけを import します。OpenAI の証明は import しません。

`semantic-gap-audit/Gap.lean` が直接 import するのは：

```lean
import ClaySpec
import NavierStokes.ComparatorDefinitions
```

だけで、座標微分と Fréchet 微分、発散、対流項、Laplacian、圧力勾配、時間微分、減衰、周期性、エネルギーの対応を形式的に証明します。

**非存在**を移すために重要な向きは：

```text
Comparator で許容されるデータ  →  Clay で許容されるデータ
Clay 解                          →  Comparator 解
```

最終 theorem は：

```lean
SemanticGap.ComparatorOptionC_to_ClayOptionC :
  ComparatorOptionC → ClayOptionC

SemanticGap.ComparatorOptionD_to_ClayOptionD :
  ComparatorOptionD → ClayOptionD

SemanticGapAdapter.openAI_to_ClayOptionC : ClaySpec.ClayOptionC
SemanticGapAdapter.openAI_to_ClayOptionD : ClaySpec.ClayOptionD
```

## 何がまだ人間の判断を必要とするか？

避けられない境界が一つあります：

```text
Fefferman の数学文章  →  ClaySpec.lean
```

監査はこの面を小さく保っています。`ClaySpec.lean` は 228 行です。主要な解釈上の選択は `semantic-gap-audit/CLAUSE_COMPARISON.md` に明記されています。

## PASS の意味

技術的 PASS は、固定された OpenAI commit において、Lean・公式 Comparator・nanoda が受理した theorem が、独立に書かれた Fefferman/Clay 対応 Lean 仕様の (C) と (D) を、明示された人間の解釈境界のもとで導くことを意味します。

これは Clay Mathematics Institute が公式に結果を受理したことや Millennium Prize を授与したことを意味しません。

## 最初に読むファイル

1. `NAVIER_STOKES_AUDIT.md`
2. `semantic-gap-audit/CLAUSE_COMPARISON.md`
3. `semantic-gap-audit/ClaySpec.lean`
4. `semantic-gap-audit/Gap.lean`
5. `audit-artifacts/logs/comparator-systemd.log`

## 固定 baseline

```text
OpenAI commit: 8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538
Lean:          v4.34.0-rc2
Lean commit:   6a10ac8c22beadecabdbb0919c2b50214762f91d
Mathlib:       85e3a25e006c35636f0e53b0e9296caca2685bc0
Comparator:    19e111e2141cf333c7daff0f64c5f24acc91dd2e
```

---

## 初心者向け用語集

- **Theorem / 定理** — 数学的主張とその証明。
- **Lean** — 機械で検査可能な形で数学を書くための証明支援系。
- **Kernel** — proof object を最終確認する Lean の小さな信頼部分。
- **Build / compile** — Lean に形式ファイルを処理・検査させること。`sorry` があっても build できる場合があるため、公理依存も確認する。
- **`sorry`** — 未完成の証明を明示する穴。
- **Axiom / 公理** — 開発内部では証明せずに使用する前提。
- **Comparator** — Challenge と Solution と許可公理を外部から確認するシステム。
- **nanoda** — export された Lean 証明を別実装で再検査する checker。
- **Commit** — Git リポジトリの特定時点の正確なスナップショット。
- **SHA-256** — ファイルのデジタル指紋。
- **`ClaySpec.lean`** — Clay/Fefferman statement の独立形式化。
- **`Gap.lean`** — Comparator → 独立 ClaySpec の形式証明。
- **`Adapter.lean`** — OpenAI theorem と独立 bridge の最終合成。

## ライセンスと引用

本監査のために作成されたオリジナルの Lean／ソースコードは
[Apache License 2.0](LICENSES/Apache-2.0.txt) で提供されます。本監査の
オリジナルの報告書、文書、翻訳は
[Creative Commons Attribution 4.0 International](LICENSES/CC-BY-4.0.txt)
（CC BY 4.0）で提供されます。

適用されるライセンスの下で、再利用、変更、再配布、商用利用が可能であり、
帰属表示が必要です。学術的または技術的な成果で本監査、その形式化、または
検証結果を利用、論評、改変、あるいは実質的に依拠する場合は、
[CITATION.cff](CITATION.cff) に従って本リポジトリを引用してください。
本監査の引用は、上流の OpenAI の成果やその他の第三者資料に対する適切な
引用・帰属表示に代わるものではありません。

> Francesco Antonio De Luca (2026). “Independent Verification of OpenAI's
> Navier–Stokes Formal Proof.” Version 1.0.1. GitHub repository.
> <https://github.com/francescoantoniodeluca/navier-stokes-formal-audit>

第三者資料には元の権利とライセンスが適用されます。
[THIRD_PARTY.md](THIRD_PARTY.md) と [LICENSE.md](LICENSE.md) を参照してください。
