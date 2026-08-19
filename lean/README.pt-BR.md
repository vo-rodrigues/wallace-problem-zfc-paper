# Verificação em Lean do paper sobre o problema de Wallace

[English](README.md)

Este diretório é um acompanhamento autocontido, em Lean 4, do paper
[arXiv:2608.17317](https://arxiv.org/abs/2608.17317), cujas fontes estão em `../paper`. A
formalização fecha os três enunciados principais impressos na introdução:

| Enunciado do paper | Declaração Lean |
| --- | --- |
| `thm:main`: todo grupo abeliano sem torção de cardinalidade contínuo | `Wallace.torsionFreeAbelianGroup_mainTheorem_exact` |
| `prop:rational`: `ℚ^(𝔠)` e o grupo aditivo de `ℝ` | `Wallace.continuumRationalGroup_and_real_mainTheorem` |
| `cor:wallace`: um semigrupo de Wallace comutativo e Tychonoff | `Wallace.commutativeTychonoffWallaceCounterexampleExists` |

A versão `Wallace.torsionFreeAbelianGroup_mainTheorem` registra ainda uma uniformidade de grupo
compatível e totalmente limitada. O caso Baer--Specker é
`Wallace.baerSpeckerGroup_mainTheorem`. O ponto de entrada público é `import Wallace`.

## O que foi formalizado

A árvore de prova inclui o lema de coordenatização
`ℤ^(𝔠) ≤ G ≤ ℚ^(𝔠)`, Kronecker uniforme, deleção limitada, codificação triangular,
ultrafiltros de blocos, fusão local, extensão transfinita, a família separadora de caracteres,
a topologia inicial e a passagem ao cone não negativo. A proposição de §10 sobre fechos de
subconjuntos infinitos também foi formalizada para a topologia construída. Foi formalizada
ainda a equivalência linear racional `ℚ^(𝔠) ≃ₗ[ℚ] ℝ` e o transporte da construção para
`(ℝ,+)`, bem como a proposição de §10 sobre grupos monotéticos sem conjuntos adequados infinitos.

No corolário de Wallace, `AddCommMonoid` e `T35Space` fazem parte do próprio tipo do teorema;
portanto comutatividade e a propriedade Tychonoff não ficam apenas em comentários.

## Como reproduzir

Com [elan](https://github.com/leanprover/elan) instalado, abra um terminal neste diretório
`lean` e execute:

```text
lake env lean --version
lake exe cache get
lake --rehash --wfail build
lake env lean Wallace/StatementAudit.lean
lake env lean Wallace/Audit.lean
```

A versão deve ser Lean `4.30.0`; o Mathlib está fixado em `v4.30.0`. O comando do cache pode ser
omitido se as dependências já estiverem instaladas. Não execute `lake update` durante a
reprodução, pois isso mudaria a base auditada.

`StatementAudit.lean` reescreve os enunciados públicos de forma independente. Ele deixa de
compilar se o teorema universal for reduzido ao grupo livre, se o caso real desaparecer ou se o
corolário perder comutatividade ou Tychonoff. `Audit.lean` percorre transitivamente as provas e
rejeita `sorry` e axiomas fora de:

```text
propext
Classical.choice
Quot.sound
```

Assim, não há hipótese de CH, MA, ultrafiltros seletivos nem axioma criado para o projeto. A
base de confiança continua sendo a usual: o kernel e o compilador do Lean, as definições do
Mathlib fixado e a correspondência matemática documentada em [AUDIT.md](AUDIT.md).

## Limite declarado

As três conclusões principais, o núcleo construtivo das §§2--9 e as duas proposições internas de
§10 estão formalizados. Os resultados restantes de §10 não são reivindicados como formalizados:

- `cor:bicyclic`, `cor:paratopological` e `cor:monothetic-monoid` usam construções substanciais
  de artigos externos que não estão no Mathlib fixado.

Em vez de transformar essas referências externas em axiomas, elas foram deixadas explicitamente
fora do escopo. Isso preserva a natureza totalmente incondicional de cada teorema anunciado por
este acompanhamento.

Para a correspondência completa entre paper e código, consulte [AUDIT.md](AUDIT.md). Para a
checagem de uma versão de divulgação, consulte [REPRODUCIBILITY.md](REPRODUCIBILITY.md).
