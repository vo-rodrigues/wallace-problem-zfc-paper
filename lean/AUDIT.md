# Paper-to-Lean correspondence audit

This document audits the formalization under `lean/` against the paper sources under `../paper`
in this release. The comparison is based on theorem types and their transitive dependencies, not
on names or comments alone.

## Executive result

The formalization contains kernel-checked proofs of the three principal statements in the
introduction, with their printed scopes:

1. the main theorem is universal over every torsion-free Abelian group of cardinality continuum;
2. the rational proposition covers both `ℚ^(𝔠)` and the additive group of `ℝ`;
3. the Wallace existential explicitly carries a commutative monoid structure and a Tychonoff
   (`T35Space`) topology.

An earlier development endpoint for the main theorem only exposed the special group `ℤ^(𝔠)`.
The modules `TorsionFreeCoordinate.lean`, `PackageTransport.lean`, and `GeneralMain.lean`
formalize the missing algebraic reduction and pull the rational construction back to an
arbitrary group.  `RealMain.lean` closes the real-group presentation, and
`TychonoffWallace.lean` strengthens the existential Wallace type to include every adjective in
the paper.

## Public statement correspondence

| Paper | Exact formal declaration | Status |
| --- | --- | --- |
| `lem:torsion-free-coordinatization` | `RationalCoordinatization.exists_coordinatization` | checked; injective `G →+ ℚ^(𝔠)` and a homomorphic preimage of all of `ℤ^(𝔠)` |
| `thm:main` | `torsionFreeAbelianGroup_mainTheorem_exact` | checked with the same universal quantification and four printed topological conclusions |
| strengthened internal form of `thm:main` | `torsionFreeAbelianGroup_mainTheorem` | checked; adds a compatible totally bounded uniform group structure |
| free-Abelian specialization | `continuumFreeAbelianGroup_mainTheorem` | checked |
| Baer--Specker specialization | `baerSpeckerGroup_mainTheorem` | checked, including `#(ℕ → ℤ) = 𝔠` |
| `prop:rational`, `ℚ^(𝔠)` | `RationalAssembly.continuumRationalGroup_mainTheorem` | checked |
| `prop:rational`, `(ℝ,+)` | `realAdditiveGroup_mainTheorem` | checked through an explicit rational-linear equivalence |
| `cor:wallace` | `commutativeTychonoffWallaceCounterexampleExists` | checked; `AddCommMonoid`, `T35Space`, countable compactness, continuity, cancellation, and a nonunit are in the type |
| `prop:large-closures` | `torsionFreeAbelianGroup_largeClosures` | checked for the named topology produced by the general construction |
| `prop:suitable-sets` | `suitableSets_proposition` | checked with an explicit infinite monothetic countably compact group witness and a literal suitable-set definition |

The corresponding independent restatements are in `Wallace/StatementAudit.lean`.  They do not
use aliases for the printed propositions.  Compiling that file checks the scopes a second time;
its `#check` commands print the inferred public types for a third human-readable inspection.

### Literal type of the main theorem

The exact projection has the following logical shape:

```lean
theorem torsionFreeAbelianGroup_mainTheorem_exact
    (G : Type) [AddCommGroup G] [IsAddTorsionFree G]
    (hcard : #G = 𝔠) :
    ∃ topology : TopologicalSpace G,
      @IsTopologicalAddGroup G topology _ ∧
      @T2Space G topology ∧
      @CountablyCompactSpace G topology ∧
      (∀ (s : ℕ → G) (x : G),
        Filter.Tendsto s Filter.atTop (@nhds G topology x) →
          ∀ᶠ n in Filter.atTop, s n = x)
```

There is no freeness, divisibility, chosen basis, CH, MA, or ultrafilter hypothesis in this
statement.  The required choices and free ultrafilters are constructed internally using
classical choice.

### Literal type of the Wallace corollary

The existential target is definitionally:

```lean
∃ (S : Type) (topology : TopologicalSpace S) (monoid : AddCommMonoid S),
  @T35Space S topology ∧
    @IsWallaceSemigroup S topology monoid.toAddMonoid
```

`IsWallaceSemigroup` expands to continuous addition, two-sided cancellation, Hausdorffness,
countable compactness, and the existence of a noninvertible element.  The nonnegative cone is
the concrete witness.  Since its topology is induced from a group embedded in a product of
circles, `T35Space` is proved rather than postulated.

## Proof correspondence by section

| Paper section | Mathematical step | Formal declarations/modules | Status |
| --- | --- | --- | --- |
| §2 | torsion-free coordinatization | `RationalCoordinatization.mk_divisibleHull`, `rank_divisibleHull`, `integralBasis`, `exists_coordinatization` | checked |
| §2 | pullback from the rational ambient group | `FullCharacterPackage.pullback`, `RationalCoordinatization.fullCharacterPackage` | checked |
| §2 | nonzero ultrafilter limits imply the topological conclusions | `FullCharacterPackage.initial_countablyCompactSpace`, `initial_onlyEventuallyConstantConvergentSequences` | checked |
| §2 | separated initial topology and precompact uniformity | `SeparationInterface.lean`, `FullTopology.lean` | checked |
| §3 | exact extension of homomorphisms and double annihilator | `exists_character_of_respectsRelations`, `mem_iff_annihilates_integerAnnihilator` | checked |
| §3 | Arzelà--Ascoli and a uniform frequency set | `isCompact_closure_oneLipschitzHalfRangeFamily`, `exists_uniform_frequency_set` | checked |
| §3 | uniform finite Kronecker lemma | `exists_uniform_kronecker_bound` | checked |
| §4 | bounded independent extraction and integer dependence | `exists_boundedIndependent_finset`, `integerDependenceBound`, `deletionIndependenceBound` | checked |
| §4 | bounded deletion | `FiniteCombinatorics.bounded_deletion` | checked |
| §4 | one fusion step, including absence of a short mixed relation | `exists_one_fusion_step` | checked |
| §5 | triangular enumeration of all injective sequences | `triangularSequenceEquiv`, `triangular_block_preprocess` and rational counterparts | checked |
| §5 | consecutive blocks and the schedule `N_l,S_l,R_l,ε_l,Q_l,M_l` | `FusionSchedule.lean`, `blockPositions*` | checked |
| §5 | almost-disjoint labels, density filters, free ultrafilters | `MathlibFoundations.lean`, `BlockFilters.lean`, `ConcreteData.lean`, `RationalData.lean` | checked |
| §6 | countable closure and local disjointization | `CountableClosure.lean`, `CountableDisjointization.lean`, `ConcreteLocalSetup.lean`, rational counterparts | checked |
| §6 | initial character with prescribed half value | `exists_character_apply_eq_half` | checked |
| §6 | local fusion, limits, and the `2 ε_l` estimate | `LocalFusion.lean`, `BlockLimit.lean`, `ConcreteFusionRun.localRunCertificate`, rational counterpart | checked |
| §7 | transfinite extension preserving prescribed limits | `TransfiniteExtension.globalCharacter_admissible`, `GlobalAssembly.lean` | checked |
| §7 | coherent extension from `ℤ` to `ℚ` | `extendRationalCoordinate`, `RationalTransfiniteExtension.globalCharacter_admissible` | checked |
| §8 | separating family and initial topology | `GlobalAssembly.separationPackage`, `RationalAssembly.fullCharacterPackage`, `FullTopology.lean` | checked |
| §8 | free and rational group topologies | `FullTopologyMain.lean`, `RationalAssembly.lean` | checked |
| §9 | nonnegative cone, countable compactness, cancellation, nonunit | `Result.lean`, `Main.lean` | checked |
| §9 | commutativity and Tychonoffness in the public existential | `FullCharacterPackage.initial_t35Space`, `commutativeTychonoffWallaceCounterexampleExists` | checked |
| §10 | closures of infinite subsets have cardinality continuum | `RationalCoordinatization.infinite_closure_card_eq_continuum`, `torsionFreeAbelianGroup_largeClosures` | checked |
| §10 | monothetic closed cyclic subgroup and absence of infinite suitable sets | `topologicalClosure_zmultiples_isMonothetic`, `suitableSet_finite`, `suitableSets_proposition` | checked |

## Representation choices

These are definitional or proof-engineering choices and do not weaken the results:

- `𝕋` is `UnitAddCircle`, Mathlib's additive circle `ℝ/ℤ`;
- direct sums are `Finsupp` types;
- `𝔠` is `Cardinal.continuum` and the theorem uses `G : Type` to avoid irrelevant universe
  lifts at this fixed cardinal;
- the divisible hull replaces the tensor-product presentation in the proof of the
  coordinatization lemma; it is a rational vector space with the same universal algebraic role;
- the chosen rational basis is rescaled so that every basis vector is literally the image of an
  element of `G`; `embedding_integerCoordinatePreimage` then proves containment of the entire
  integer direct sum;
- precompactness is certified by a compatible totally bounded uniform space;
- several finite approximation lemmas also cover the empty tuple, a harmless strengthening;
- the topology on `ℝ` is transported along an explicit additive equivalence and is not asserted
  to be the usual Euclidean topology.
- the large-closures proof uses continuum many almost-disjoint binary branches to produce
  distinct coded sequences inside an infinite set; this replaces the paper's enumeration by
  continuum many bijections and yields the same cardinal estimate.

## Unformalized external §10 corollaries

The following statements are intentionally not listed as Lean theorems in this release:

| Paper statement | Reason |
| --- | --- |
| `cor:bicyclic` | Uses the external construction in Banakh--Dimitrova--Gutik, Theorem 6.6; no corresponding formal library is present. |
| `cor:paratopological` | Uses the external construction in Banakh--Ravsky, Lemma 3.21 and Example 3.22; no corresponding formal library is present. |
| `cor:monothetic-monoid` | Uses the external construction in Banakh--Bardyla--Guran--Gutik--Ravsky, Remark 4.5; no corresponding formal library is present. |

Formalizing a cited external implication by declaring it as an axiom would contradict the stated
trust policy.  Therefore these three external corollaries remain an explicit scope boundary.
The main theorem on which they rely is fully formalized.

## Kernel and axiom audit

After a warning-free build, run:

```text
lake env lean Wallace/StatementAudit.lean
lake env lean Wallace/Audit.lean
```

`audit_decl` computes the transitive axiom set for more than fifty milestones.  It fails on
`sorryAx` and on any name outside:

```text
propext
Classical.choice
Quot.sound
```

The public conclusions are also passed to `#print axioms` so that Lean itself prints their
dependencies.  This checks the proof terms, not the prose in this file.  The remaining trusted
boundary is the standard one for Lean developments: Lean's kernel/compiler, the pinned Mathlib
source, and the mathematical adequacy of the selected definitions.
