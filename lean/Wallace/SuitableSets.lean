import Wallace.FullTopologyMain
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Monothetic groups and suitable sets

This module formalizes Proposition `prop:suitable-sets` from Section 10.  It first records the
standard definitions and the general topological lemma used in the paper, and then obtains the
claimed group as the closure of an infinite cyclic subgroup of the group constructed in
`Wallace.FullTopologyMain`.
-/

open Filter Set Topology

namespace Wallace

noncomputable section

open TriangularPreprocess

/-- A topological additive group is monothetic when one element algebraically generates a dense
subgroup. -/
def IsMonothetic (G : Type*) [TopologicalSpace G] [AddGroup G] : Prop :=
  ∃ g : G, Dense (AddSubgroup.zmultiples g : Set G)

/-- A suitable set is discrete, becomes closed after adjoining zero, and topologically generates
the ambient group. -/
def IsSuitableSet {G : Type*} [TopologicalSpace G] [AddGroup G] (S : Set G) : Prop :=
  IsDiscrete S ∧
    IsClosed (S ∪ {0}) ∧
    Dense (AddSubgroup.closure S : Set G)

/-- Every convergent sequence is trivial in the usual sense: it is eventually equal to its
limit. -/
def HasNoNontrivialConvergentSequences (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (s : ℕ → X) (x : X), Tendsto s atTop (nhds x) → ∀ᶠ n in atTop, s n = x

/-- The topological core of the suitable-set argument: an infinite discrete set whose union with
`0` is closed admits an injective enumeration converging to `0` in a countably compact T₁
space. -/
theorem exists_injective_sequence_tendsto_zero_of_infinite_discrete
    {G : Type*} [TopologicalSpace G] [Zero G] [T1Space G] [CountablyCompactSpace G]
    {S : Set G} (hSinf : S.Infinite) (hSdisc : IsDiscrete S)
    (hSclosed : IsClosed (S ∪ {0})) :
    ∃ s : ℕ → G, Function.Injective s ∧ Tendsto s atTop (nhds 0) := by
  let e : ℕ ↪ S := hSinf.natEmbedding
  let s : ℕ → G := fun n ↦ e n
  have hs_mem (n : ℕ) : s n ∈ S := (e n).property
  have hs_inj : Function.Injective s := Subtype.val_injective.comp e.injective
  refine ⟨s, hs_inj, tendsto_def.mpr ?_⟩
  intro U hU
  by_contra hEventually
  have hFrequently : ∃ᶠ n in atTop, s n ∉ U := by
    change ¬ ∀ᶠ n in atTop, s n ∈ U at hEventually
    exact not_eventually.mp hEventually
  let I : Set ℕ := {n | s n ∉ U}
  let B : Set G := s '' I
  have hIinf : I.Infinite := by
    exact Nat.frequently_atTop_iff_infinite.mp hFrequently
  have hBinf : B.Infinite := hIinf.image hs_inj.injOn
  have hBsubS : B ⊆ S := by
    rintro _ ⟨n, _hn, rfl⟩
    exact hs_mem n
  obtain ⟨x, _hx, hxacc⟩ :=
    CountablyCompactSpace.isCountablyCompact_univ.exists_accPt_of_infinite
      (subset_univ B) hBinf
  have hxClosureB : x ∈ closure B := hxacc.clusterPt.mem_closure
  have hxClosed : x ∈ S ∪ {0} :=
    (closure_minimal (hBsubS.trans subset_union_left) hSclosed) hxClosureB
  have hx_ne_zero : x ≠ 0 := by
    intro hx
    subst x
    obtain ⟨y, ⟨hyU, hyB⟩, _hy_ne⟩ := accPt_iff_nhds.mp hxacc U hU
    obtain ⟨n, hn, rfl⟩ := hyB
    exact hn hyU
  have hxS : x ∈ S := by
    simpa [hx_ne_zero] using hxClosed
  have hxaccS : AccPt x (𝓟 S) :=
    hxacc.mono (principal_mono.mpr hBsubS)
  exact hxaccS.ne (isDiscrete_iff_nhdsNE.mp hSdisc x hxS)

/-- In a countably compact T₁ space with no nontrivial convergent sequences, every suitable set
is finite. -/
theorem suitableSet_finite
    {G : Type*} [TopologicalSpace G] [AddGroup G] [T1Space G] [CountablyCompactSpace G]
    (hseq : HasNoNontrivialConvergentSequences G) {S : Set G}
    (hS : IsSuitableSet S) : S.Finite := by
  by_contra hSfin
  obtain ⟨s, hs_inj, hs_zero⟩ :=
    exists_injective_sequence_tendsto_zero_of_infinite_discrete
      hSfin hS.1 hS.2.1
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hseq s 0 hs_zero)
  have hs_eq : s N = s (N + 1) := (hN N le_rfl).trans (hN (N + 1) (by omega)).symm
  exact (Nat.ne_of_lt (Nat.lt_succ_self N)) (hs_inj hs_eq)

/-- The closure of a cyclic subgroup, equipped with its subspace topology, is monothetic. -/
theorem topologicalClosure_zmultiples_isMonothetic
    {G : Type*} [TopologicalSpace G] [AddGroup G] [IsTopologicalAddGroup G]
    (g : G) : IsMonothetic (AddSubgroup.zmultiples g).topologicalClosure := by
  let Z : AddSubgroup G := AddSubgroup.zmultiples g
  let H : AddSubgroup G := Z.topologicalClosure
  let gH : H := ⟨g, Z.le_topologicalClosure (by simp [Z])⟩
  refine ⟨gH, ?_⟩
  have hDense : DenseRange (Set.inclusion Z.le_topologicalClosure) := by
    apply (denseRange_inclusion_iff Z.le_topologicalClosure).2
    rw [AddSubgroup.topologicalClosure_coe]
  have hRange :
      Set.range (fun z : ℤ ↦ z • gH) =
        Set.range (Set.inclusion Z.le_topologicalClosure) := by
    ext x
    simp only [Set.mem_range]
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨⟨z • g, by simp [Z]⟩, ?_⟩
      apply Subtype.ext
      simp [gH]
    · rintro ⟨y, rfl⟩
      obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp y.property
      refine ⟨z, ?_⟩
      apply Subtype.ext
      simpa [gH] using hz
  rw [AddSubgroup.coe_zmultiples, hRange]
  exact hDense

/-- The property of having no nontrivial convergent sequences passes to every subspace. -/
theorem HasNoNontrivialConvergentSequences.subtype
    {X : Type*} [TopologicalSpace X]
    (hseq : HasNoNontrivialConvergentSequences X) (S : Set X) :
    HasNoNontrivialConvergentSequences S := by
  intro s x hs
  have hs' : Tendsto (fun n ↦ (s n : X)) atTop (nhds (x : X)) :=
    (continuous_subtype_val.tendsto x).comp hs
  filter_upwards [hseq (fun n ↦ (s n : X)) (x : X) hs'] with n hn
  exact Subtype.ext hn

/-- The exact conclusion of Proposition `prop:suitable-sets`, with all algebraic and topological
structures exposed in the proposition rather than hidden in local instances. -/
def SuitableSetsConclusion : Prop :=
  ∃ (G : Type) (group : AddCommGroup G) (topology : TopologicalSpace G),
    @IsTopologicalAddGroup G topology group.toAddGroup ∧
      @T2Space G topology ∧
      @CountablyCompactSpace G topology ∧
      Infinite G ∧
      @IsMonothetic G topology group.toAddGroup ∧
      @HasNoNontrivialConvergentSequences G topology ∧
      (∀ S : Set G, @IsSuitableSet G topology group.toAddGroup S → S.Finite)

/-- **Proposition `prop:suitable-sets` (Section 10).**  There exists an infinite monothetic
Hausdorff countably compact topological group without nontrivial convergent sequences and
without infinite suitable sets. -/
theorem suitableSets_proposition : SuitableSetsConclusion := by
  let C : SeparationPackage ContinuumIndex := continuumFullSeparationPackage
  let ambientTopology : TopologicalSpace TriangularPreprocess.ContinuumFreeGroup :=
    C.initialTopology
  letI : TopologicalSpace TriangularPreprocess.ContinuumFreeGroup := ambientTopology
  letI : IsTopologicalAddGroup TriangularPreprocess.ContinuumFreeGroup :=
    C.initial_isTopologicalAddGroup
  letI : T2Space TriangularPreprocess.ContinuumFreeGroup := C.initial_t2Space
  letI : CountablyCompactSpace TriangularPreprocess.ContinuumFreeGroup :=
    C.initial_countablyCompactSpace
  letI : Infinite ContinuumIndex := continuumIndex_infinite
  let i : ContinuumIndex := Classical.choice inferInstance
  let g : TriangularPreprocess.ContinuumFreeGroup := Finsupp.single i 1
  have hg : g ≠ 0 := by
    simp [g]
  let Z : AddSubgroup TriangularPreprocess.ContinuumFreeGroup :=
    AddSubgroup.zmultiples g
  let H : AddSubgroup TriangularPreprocess.ContinuumFreeGroup := Z.topologicalClosure
  let gH : H := ⟨g, Z.le_topologicalClosure (by simp [Z])⟩
  have hgH : gH ≠ 0 := by
    intro h
    apply hg
    have h' := congrArg Subtype.val h
    simpa [gH] using h'
  letI : Infinite H :=
    Infinite.of_injective (fun z : ℤ ↦ z • gH) (smul_left_injective ℤ hgH)
  letI : CountablyCompactSpace H :=
    isCountablyCompact_iff_countablyCompactSpace.mp
      Z.isClosed_topologicalClosure.isCountablyCompact
  have hmono : IsMonothetic H := by
    simpa [H, Z] using topologicalClosure_zmultiples_isMonothetic g
  have hseqAmbient :
      HasNoNontrivialConvergentSequences TriangularPreprocess.ContinuumFreeGroup :=
    C.initial_onlyEventuallyConstantConvergentSequences
  have hseqH : HasNoNontrivialConvergentSequences H :=
    hseqAmbient.subtype (H : Set TriangularPreprocess.ContinuumFreeGroup)
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hmono, hseqH, ?_⟩
  intro S hS
  exact suitableSet_finite hseqH hS

end

end Wallace
