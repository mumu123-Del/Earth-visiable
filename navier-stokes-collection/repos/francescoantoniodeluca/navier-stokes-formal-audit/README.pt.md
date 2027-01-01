[English](README.md) · [Français](README.fr.md) · [Italiano](README.it.md) · [中文](README.zh-CN.md) · [العربية](README.ar.md) · [Русский](README.ru.md) · [Deutsch](README.de.md) · [Español](README.es.md) · [한국어](README.ko.md) · [日本語](README.ja.md) · [Português](README.pt.md)


<p align="center">
  <a href="https://openai.com/index/navier-stokes-solution/">
    <img src="https://images.ctfassets.net/kftzwdyauwt9/75EbpsuBOy5LbUgCppWXD1/88da8c19dcf76d6f4f8fd7485dcb6346/navier-stokes-light-master.png?w=1920&q=80&fm=webp" alt="OpenAI Navier–Stokes vortex visualization" width="920">
  </a>
</p>

<p align="center"><em>Visualização da OpenAI do mecanismo de vórtice descrito em seu anúncio sobre Navier–Stokes. <a href="https://openai.com/index/navier-stokes-solution/">OpenAI source</a>.</em></p>

# Guia para não programadores: como verificar o resultado formal de Navier–Stokes da OpenAI

> **Você não precisa saber programação, Lean ou mecânica dos fluidos avançada para entender o que está sendo verificado aqui.** Esta página começa do zero e depois oferece três níveis de verificação: 5 minutos para conferir as evidências, cerca de 30 minutos para uma nova checagem automática e uma reprodução completa.

## Prova upstream auditada

- Repositório oficial: [`openai/NavierStokesAndEuler`](https://github.com/openai/NavierStokesAndEuler)
- Commit exato auditado: [`8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538`](https://github.com/openai/NavierStokesAndEuler/commit/8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538)
- Página oficial da OpenAI: [On the Navier–Stokes Millennium Prize Problem](https://openai.com/index/navier-stokes-solution/)

Este repositório é uma auditoria independente da prova formal da OpenAI no commit exato acima. Não é um repositório oficial da OpenAI.


## 🔎 Verificar rapidamente o resultado

Se quiser examinar primeiro as evidências mais importantes, comece por estes arquivos:

| | File |
|---|---|
| **Auditoria adversarial final** | [`FINAL_RED_TEAM_AUDIT.md`](FINAL_RED_TEAM_AUDIT.md) |
| **Auditoria técnica completa** | [`NAVIER_STOKES_AUDIT.md`](NAVIER_STOKES_AUDIT.md) |
| **Comparação cláusula por cláusula Clay ↔ Comparator** | [`semantic-gap-audit/CLAUSE_COMPARISON.md`](semantic-gap-audit/CLAUSE_COMPARISON.md) |
| **Especificação Clay independente** | [`semantic-gap-audit/ClaySpec.lean`](semantic-gap-audit/ClaySpec.lean) |
| **Ponte semântica independente** | [`semantic-gap-audit/Gap.lean`](semantic-gap-audit/Gap.lean) |
| **Composição ponta a ponta OpenAI → Clay** | [`semantic-gap-audit/Adapter.lean`](semantic-gap-audit/Adapter.lean) |
| **Log Comparator + nanoda + kernel Lean** | [`audit-artifacts/logs/comparator-systemd.log`](audit-artifacts/logs/comparator-systemd.log) |
| **Código de saída do build global** | [`audit-artifacts/logs/lake-build-global.exit`](audit-artifacts/logs/lake-build-global.exit) |


## Começando do zero: o que é o problema de Navier–Stokes?

As equações de Navier–Stokes são equações matemáticas usadas para descrever o movimento de fluidos. De maneira muito simplificada, elas descrevem como grandezas como velocidade e pressão evoluem quando um fluido se move.

A parte famosa e difícil não é escrever as equações. A questão é saber se, em três dimensões espaciais, dados iniciais suficientemente regulares sempre produzem uma solução que permanece suave para todo tempo futuro, ou se uma singularidade real — um breakdown — pode ocorrer.

Esse é um dos **Problemas do Milênio** do Clay Mathematics Institute. O enunciado oficial de Charles Fefferman apresenta várias alternativas aceitáveis. A formalização da OpenAI auditada aqui busca as duas alternativas de **breakdown**, chamadas **(C)** e **(D)**:

- **(C)** trata do espaço inteiro `ℝ³` e de uma classe de soluções com energia uniformemente limitada;
- **(D)** trata do caso periódico, o toro tridimensional `ℝ³/ℤ³`.

Portanto, “resolver o problema” aqui não significa calcular uma simulação específica de fluido. Significa provar uma afirmação matemática geral: existem dados suaves admissíveis para os quais a solução global suave exigida não existe.

## O que a OpenAI publicou?

A OpenAI publicou um grande desenvolvimento matemático formalizado no assistente de provas Lean. No final aparecem dois teoremas destinados a estabelecer as alternativas Clay (C) e (D).

Em um artigo matemático tradicional, especialistas humanos leem a demonstração. Uma **prova formal** adiciona uma segunda camada: cada passo lógico é escrito em uma linguagem precisa o bastante para que um pequeno verificador possa conferi-lo.

Esse verificador é o **kernel do Lean**.

```text
artigo tradicional
    humanos conferem os argumentos

prova formal em Lean
    o matemático escreve a prova
              ↓
    Lean cria um objeto de prova preciso
              ↓
    o kernel verifica cada dependência lógica
```

Se faltar um passo necessário, o teorema final não pode ser construído — a menos que exista explicitamente uma hipótese ou um marcador como `sorry`. Por isso esta auditoria faz mais do que executar `lake build`: ela também inspeciona os axiomas usados pelos teoremas finais e os `sorry` intencionais.

## O que o Lean pode realmente garantir?

Se o Lean aceita uma prova de um enunciado formal `X`, então, dentro do pequeno kernel confiável e dos axiomas declarados, temos uma garantia muito forte de que o objeto de prova realmente demonstra **X**.

Mas sobra outra pergunta:

> **X é realmente a tradução correta do problema escrito no PDF oficial do Clay?**

Um assistente de provas não consegue decidir isso apenas lendo prosa matemática. Por isso a auditoria separa três verificações:

```text
A. A OpenAI realmente construiu uma prova aceita pelo kernel?
B. O teorema provado pela OpenAI é exatamente o exigido pela Challenge do Comparator?
C. O enunciado Comparator realmente implica uma formalização independente do enunciado Clay?
```

## A cadeia completa, em linguagem simples

```text
1. construção matemática da OpenAI
              ↓
2. teoremas finais em Lean
              ↓
3. Comparator verifica o teorema exato solicitado
              ↓
4. kernel Lean + verificador independente nanoda aceitam a prova
              ↓
5. Gap.lean independente prova Comparator → ClaySpec
              ↓
6. Adapter.lean compõe tudo em ClayOptionC e ClayOptionD
```

O último arquivo contém teoremas Lean reais:

```lean
SemanticGapAdapter.openAI_to_ClayOptionC : ClaySpec.ClayOptionC
SemanticGapAdapter.openAI_to_ClayOptionD : ClaySpec.ClayOptionD
```

Quando `Adapter.lean` é aceito, Lean verifica a **composição de toda a cadeia formal**. Se um teorema anterior tiver o tipo errado, se a ponte semântica estiver na direção lógica errada ou se faltar uma hipótese, o termo final não passa pelo type-checking.

## Por que existe uma `ClaySpec.lean` independente?

Seria circular pedir ao próprio código da OpenAI que definisse o significado do enunciado Clay. Por isso a auditoria contém uma `ClaySpec.lean` separada, com cerca de 228 linhas, escrita a partir do enunciado Fefferman/Clay e importando somente Mathlib.

Depois `Gap.lean` precisa provar formalmente que a formulação Comparator é forte o bastante para implicar essa formulação Clay independente. É aí que são verificadas diferenças como derivadas coordenadas e derivadas de Fréchet, divergência, convecção, Laplaciano, gradiente de pressão, decaimento, periodicidade e energia.

## O que não pode ser delegado completamente à máquina?

Resta uma fronteira humana inevitável:

```text
PDF oficial de Fefferman
          ↓
     ClaySpec.lean
```

O kernel consegue verificar tudo **depois** que o enunciado formal foi escrito. Ele não consegue descobrir sozinho se uma frase do PDF foi traduzida incorretamente. Por isso a auditoria mantém essa superfície pequena e documenta as escolhas interpretativas.

## O que significa “PASS” — e o que não significa

Aqui **PASS** significa que, nas versões exatas fixadas pela auditoria, a cadeia da OpenAI constrói, o Comparator aceita os teoremas submetidos, o kernel Lean e o nanoda aceitam a prova, a ponte independente Comparator→Clay compila e os teoremas finais OpenAI→`ClayOptionC` / `ClayOptionD` são aceitos usando apenas os axiomas permitidos relatados.

Isso não significa que o Clay Mathematics Institute tenha aceitado oficialmente o resultado, concluído sua própria revisão ou concedido o Prêmio do Milênio.

Para quem não programa, a ideia essencial é: **a cadeia formal verificada por máquina pode ser reproduzida; a tradução do texto matemático original para `ClaySpec.lean` continua sendo uma pequena superfície humana que merece revisão matemática independente.**

## O que está sendo verificado?

```text
construção matemática da OpenAI
            ↓
       teoremas Lean
            ↓
     ComparatorSolution
            ↓
 Comparator oficial + kernel Lean + nanoda
            ↓
  enunciado Comparator exato
            ↓
    Gap.lean independente
            ↓
  ClaySpec.lean independente
            ↓
      opções Clay (C) e (D)
```

A ideia central é separar duas perguntas: **a prova está correta?** e **o enunciado provado corresponde realmente ao enunciado do Clay?**

O kernel do Lean pode garantir que um termo de prova demonstra exatamente o teorema formalizado. Sozinho, porém, ele não pode saber se esse teorema é a transcrição correta de um texto matemático em PDF. Por isso este audit contém uma `ClaySpec.lean` escrita independentemente e uma pequena ponte formal, `Gap.lean`.

## Escolha o nível de verificação

### 5 minutos — verificar a evidência registrada

É uma **verificação rápida da evidência**, não uma nova reprodução completa.

1. Abra `NAVIER_STOKES_AUDIT.md`.
2. Verifique o log do Comparator:

```bash
grep -E "nanoda kernel accepts|Lean default kernel accepts|Your solution is okay|Finished with result" \
  audit-artifacts/logs/comparator-systemd.log
cat audit-artifacts/logs/lake-build-global.exit
```

As linhas decisivas esperadas são:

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

O build global também terminou com:

```text
Build completed successfully (11251 jobs).
exit code: 0
```

### 30 minutos — recompilar a cadeia semântica independente

Clone o commit exato da OpenAI ao lado deste repositório e compile os três pequenos arquivos:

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

Se os comandos terminarem com sucesso, o seu próprio kernel Lean terá verificado novamente a especificação independente, a ponte Comparator→Clay e a composição final OpenAI→Clay.

### Verificação completa — reproduzir toda a cadeia

Para máxima independência: clone o commit fixado da OpenAI, obtenha o cache Mathlib fixado, execute o `lake build` completo, rode o Comparator oficial com `ComparatorChallenges/NavierStokes.json`, verifique o export com nanoda e o kernel Lean e compile `ClaySpec.lean`, `Gap.lean` e `Adapter.lean`.

A evidência e a proveniência registradas estão em `NAVIER_STOKES_AUDIT.md` e `audit-artifacts/logs/`.

## Por que Lean oferece uma garantia forte?

Lean não aceita um teorema porque ele “parece convincente”. Um pequeno programa confiável, o **kernel**, verifica o objeto de prova contra o tipo formal exato do teorema.

Mas Lean pode compilar um arquivo contendo `sorry`. Portanto, **“`lake build` foi bem-sucedido” não basta**.

O audit também verifica `#print axioms`, a origem dos `sorry`, que `ComparatorSolution` deriva os teoremas da construção OpenAI, a aceitação pelo Comparator oficial e a verificação independente por nanoda.

Os axiomas relatados para os teoremas finais são exatamente:

```text
[propext, Classical.choice, Quot.sound]
```

## Por que o Comparator é importante?

O Comparator separa a **Challenge** da **Solution**. A configuração fixada seleciona exatamente os dois teoremas Navier–Stokes, usa `NavierStokes.ComparatorSolution`, ativa nanoda e permite apenas os três axiomas acima. Isso impede que a solução altere silenciosamente o teorema que deveria provar.

## Por que nanoda?

A mesma prova exportada é verificada por duas implementações:

```text
proof export ──→ Lean kernel ──→ accepted
            └──→ nanoda      ──→ accepted
```

## A pergunta decisiva: o teorema do Comparator é realmente o teorema do Clay?

`semantic-gap-audit/ClaySpec.lean` foi escrito a partir do texto oficial Fefferman/Clay e importa apenas Mathlib. Ele não importa a prova da OpenAI.

`semantic-gap-audit/Gap.lean` importa diretamente apenas:

```lean
import ClaySpec
import NavierStokes.ComparatorDefinitions
```

e prova as correspondências não literais entre as duas formulações: derivadas coordenadas e de Fréchet, divergência, convecção, Laplaciano, gradiente de pressão, derivada temporal, decaimento, periodicidade e energia.

Para uma afirmação de **não existência**, a direção lógica crucial é:

```text
dados admissíveis no Comparator  →  dados admissíveis no Clay
solução Clay                    →  solução Comparator
```

Os teoremas finais são:

```lean
SemanticGap.ComparatorOptionC_to_ClayOptionC :
  ComparatorOptionC → ClayOptionC

SemanticGap.ComparatorOptionD_to_ClayOptionD :
  ComparatorOptionD → ClayOptionD

SemanticGapAdapter.openAI_to_ClayOptionC : ClaySpec.ClayOptionC
SemanticGapAdapter.openAI_to_ClayOptionD : ClaySpec.ClayOptionD
```

## O que ainda exige julgamento humano?

Resta uma fronteira inevitável:

```text
texto matemático de Fefferman  →  ClaySpec.lean
```

O audit mantém essa superfície pequena: `ClaySpec.lean` tem 228 linhas. As escolhas interpretativas estão documentadas em `semantic-gap-audit/CLAUSE_COMPARISON.md`.

## O que significa PASS?

O PASS técnico significa que, no commit fixado da OpenAI, os teoremas aceitos por Lean, pelo Comparator oficial e por nanoda implicam as opções (C) e (D) de uma especificação Lean independente do enunciado relevante de Fefferman/Clay, sujeita às fronteiras de interpretação humana documentadas.

Isso não significa que o Clay Mathematics Institute tenha aceitado oficialmente o resultado ou concedido o Millennium Prize.

## Arquivos para ler primeiro

1. `NAVIER_STOKES_AUDIT.md`
2. `semantic-gap-audit/CLAUSE_COMPARISON.md`
3. `semantic-gap-audit/ClaySpec.lean`
4. `semantic-gap-audit/Gap.lean`
5. `audit-artifacts/logs/comparator-systemd.log`

## Baseline fixada

```text
OpenAI commit: 8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538
Lean:          v4.34.0-rc2
Lean commit:   6a10ac8c22beadecabdbb0919c2b50214762f91d
Mathlib:       85e3a25e006c35636f0e53b0e9296caca2685bc0
Comparator:    19e111e2141cf333c7daff0f64c5f24acc91dd2e
```

---

## Glossário para iniciantes

- **Teorema** — afirmação matemática acompanhada de uma prova.
- **Lean** — assistente de provas que permite escrever matemática em linguagem verificável por máquina.
- **Kernel** — pequena parte confiável do Lean que verifica objetos de prova.
- **Build / compilar** — pedir ao Lean que processe e verifique os arquivos; um arquivo com `sorry` ainda pode compilar, por isso os axiomas também são verificados.
- **`sorry`** — marcador explícito de uma prova ausente.
- **Axioma** — hipótese usada sem ser provada dentro do desenvolvimento.
- **Comparator** — sistema externo que verifica Challenge, Solution e axiomas permitidos.
- **nanoda** — segundo verificador da prova Lean exportada.
- **Commit** — fotografia exata de um repositório Git.
- **SHA-256** — impressão digital de um arquivo.
- **`ClaySpec.lean`** — transcrição formal independente do enunciado Clay/Fefferman.
- **`Gap.lean`** — prova formal Comparator → especificação Clay independente.
- **`Adapter.lean`** — composição final com os teoremas da OpenAI.

## Uma segunda auditoria tentou refutar o PASS

Após a primeira auditoria, foi realizada uma segunda revisão **adversarial**, com o objetivo explícito de encontrar uma razão pela qual o PASS pudesse estar errado.

A revisão encontrou de fato problemas de documentação/proveniência de ferramentas. Eles foram corrigidos. A verificação crítica foi então repetida com ferramentas explicitamente identificadas e **nanoda aceitou a solução, o kernel Lean a aceitou, o Comparator terminou com sucesso e o veredito final do red-team permaneceu `PASS`**.

Os detalhes, os limites de confiança restantes e as notas de proveniência estão em [`FINAL_RED_TEAM_AUDIT.md`](FINAL_RED_TEAM_AUDIT.md).

## Licença e citação

O código Lean/fonte original criado especificamente para esta auditoria é
licenciado sob a [Apache License 2.0](LICENSES/Apache-2.0.txt). Relatórios,
documentação e traduções originais da auditoria são licenciados sob
[Creative Commons Attribution 4.0 International](LICENSES/CC-BY-4.0.txt)
(CC BY 4.0).

Reutilização, modificação, redistribuição e uso comercial são permitidos sob a
licença aplicável; a atribuição é obrigatória. Se um trabalho acadêmico ou
técnico usar, discutir, adaptar ou depender materialmente desta auditoria, da
sua formalização ou dos seus resultados, cite este repositório usando
[CITATION.cff](CITATION.cff). A citação da auditoria não substitui a citação ou
atribuição apropriada do trabalho upstream da OpenAI nem de outras fontes de
terceiros.

> Francesco Antonio De Luca (2026). “Independent Verification of OpenAI's
> Navier–Stokes Formal Proof.” Version 1.0.1. GitHub repository.
> <https://github.com/francescoantoniodeluca/navier-stokes-formal-audit>

Materiais de terceiros mantêm seus direitos e licenças originais. Consulte
[THIRD_PARTY.md](THIRD_PARTY.md) e [LICENSE.md](LICENSE.md).
