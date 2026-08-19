# Lean verification of the Wallace paper

[Português](README.pt-BR.md)

This directory is a self-contained Lean 4 companion to
[arXiv:2608.17317](https://arxiv.org/abs/2608.17317), whose sources are in `../paper`. It
formalizes the construction and the three principal statements printed in the introduction:

| Paper statement | Lean declaration |
| --- | --- |
| `thm:main`: every torsion-free Abelian group of cardinality continuum | `Wallace.torsionFreeAbelianGroup_mainTheorem_exact` |
| `prop:rational`: `ℚ^(𝔠)` and the additive group of `ℝ` | `Wallace.continuumRationalGroup_and_real_mainTheorem` |
| `cor:wallace`: a commutative Tychonoff Wallace semigroup | `Wallace.commutativeTychonoffWallaceCounterexampleExists` |

The stronger declaration `Wallace.torsionFreeAbelianGroup_mainTheorem` additionally exposes a
compatible totally bounded uniform group structure.  The Baer--Specker specialization is
`Wallace.baerSpeckerGroup_mainTheorem`.

The public import is:

```lean
import Wallace
```

## What is checked

The formal proof includes:

- the torsion-free coordinatization
  `ℤ^(𝔠) ≤ G ≤ ℚ^(𝔠)` via the divisible hull of `G`;
- the uniform finite Kronecker and bounded-deletion arguments;
- triangular coding, block ultrafilters, local fusion, and transfinite extension;
- the separating character family and its initial group topology;
- countable compactness and the absence of non-eventually-constant convergent sequences;
- the algebraic equivalence `ℚ^(𝔠) ≃ₗ[ℚ] ℝ` and transport of the topology to `(ℝ,+)`;
- the nonnegative-cone construction, including commutativity and the Tychonoff (`T₃.₅`)
  property in the existential Wallace statement;
- the §10 large-closures proposition for the named topology constructed on every eligible group;
- the §10 existence of an infinite monothetic countably compact group without infinite suitable
  sets.

`Wallace/StatementAudit.lean` independently restates the public propositions.  It is intended to
fail if, for example, the universal main theorem is accidentally replaced by the special case
`ℤ^(𝔠)`, the real-group conclusion is omitted, or commutativity/Tychonoffness disappears from
the Wallace corollary.

`Wallace/Audit.lean` traverses the dependencies of the principal declarations.  It rejects
`sorryAx` and every axiom other than the three standard foundations used by Lean/mathlib:

```text
propext
Classical.choice
Quot.sound
```

In particular, the formal results do not assume CH, MA, selective ultrafilters, or any
project-specific axiom.  “In ZFC” in the paper is reflected here by a classical proof with no
additional set-theoretic hypothesis; Lean's type theory, its kernel, and the pinned Mathlib
definitions remain the usual trusted formalization boundary.

## Reproduce the verification

Prerequisite: install [elan](https://github.com/leanprover/elan).  From this directory, run:

```text
lake env lean --version
lake exe cache get
lake --rehash --wfail build
lake env lean Wallace/StatementAudit.lean
lake env lean Wallace/Audit.lean
```

The first output must report Lean `4.30.0`.  The Mathlib revision is pinned to `v4.30.0` in
`lakefile.toml` and resolved in `lake-manifest.json`; do not run `lake update` during
reproduction.  `lake exe cache get` only downloads the pinned dependency artifacts and may be
skipped when they are already present.

The build uses `--rehash` to check file contents and `--wfail` to turn warnings into failures.
The final audit should print `AUDIT OK` for every milestone and the axiom list shown above for
each public conclusion.

## Source map

| Paper | Principal Lean modules |
| --- | --- |
| §2, coordinatization | `TorsionFreeCoordinate.lean`, `PackageTransport.lean`, `GeneralMain.lean` |
| §2, topological reduction | `NontrivialSequences.lean`, `MathlibFoundations.lean`, `FullTopology.lean` |
| §3 | `UniformKronecker.lean` |
| §4 | `FiniteCombinatorics.lean`, `FusionStage.lean` |
| §5 | `TriangularPreprocess.lean`, `FusionSchedule.lean`, `BlockFilters.lean`, `ConcreteData.lean` |
| §6 | `CountableClosure.lean`, `ConcreteLocalSetup.lean`, `LocalFusion.lean`, `ConcreteFusionRun.lean` |
| §7 | `TransfiniteExtension.lean`, `GlobalAssembly.lean` and their `Rational*` counterparts |
| §8 | `SeparationInterface.lean`, `FullTopology.lean`, `FullTopologyMain.lean`, `RationalAssembly.lean` |
| rational-to-real transport | `RealMain.lean` |
| §9 | `Result.lean`, `Main.lean`, `TychonoffWallace.lean` |
| §10, large closures | `LargeClosures.lean` |
| §10, suitable sets | `SuitableSets.lean` |

See [AUDIT.md](AUDIT.md) for the statement-by-statement correspondence and the precise scope of
the companion, and [REPRODUCIBILITY.md](REPRODUCIBILITY.md) for a compact release checklist.

## Scope boundary

The core proof, the three principal results above, and both internal §10 propositions are
kernel-checked.  The remaining results in §10 are not presented as formalized here:

- `cor:bicyclic`, `cor:paratopological`, and `cor:monothetic-monoid` invoke substantial external
  published constructions that are not available in the pinned Mathlib.

Those statements are therefore recorded as out of scope rather than introduced as axioms.  This
boundary is deliberate: every theorem claimed by this companion is unconditional and checked by
the Lean kernel.

## Formalization conventions

- `𝕋` is Mathlib's `UnitAddCircle`.
- `𝔠` is `Cardinal.continuum`.
- Direct sums are represented by `Finsupp`.
- Precompactness is witnessed by a compatible totally bounded uniformity.
- The universal theorem is stated for `G : Type` (Lean universe `0`), matching the paper's
  continuum-sized groups without cardinal lifts.
