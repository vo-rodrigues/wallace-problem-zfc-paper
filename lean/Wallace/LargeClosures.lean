import Wallace.GeneralMain

/-!
# Large closures in the constructed topology

This file formalizes Proposition `prop:large-closures` from Section 10 of the paper for a group
equipped with the concrete topology pulled back from the rational character package.
-/

open Cardinal Filter Set Topology

namespace Wallace

noncomputable section

namespace RationalCoordinatization

variable {G : Type} [AddCommGroup G]

/-- The concrete topology on a coordinatized group used in the proof of the general theorem. -/
@[reducible] def groupTopology (K : RationalCoordinatization G) : TopologicalSpace G :=
  K.fullCharacterPackage.initialTopology

/-- The chosen preimages of the standard rational basis vectors are pairwise distinct. -/
theorem basisPreimage_injective (K : RationalCoordinatization G) :
    Function.Injective K.basisPreimage := by
  intro i j hij
  apply Finsupp.single_left_injective (one_ne_zero : (1 : ℚ) ≠ 0)
  simpa only [K.embedding_basisPreimage] using congrArg K.embedding hij

/-- A coordinatization itself certifies that the group has cardinality continuum. -/
theorem mk_eq_continuum (K : RationalCoordinatization G) : #G = 𝔠 := by
  apply le_antisymm
  · rw [← RationalTriangularPreprocess.mk_continuumRationalGroup]
    exact Cardinal.mk_le_of_injective K.embedding_injective
  · rw [← TriangularPreprocess.mk_continuumIndex]
    exact Cardinal.mk_le_of_injective K.basisPreimage_injective

/-- An injective enumeration of one branch of the fixed continuum-sized almost-disjoint family. -/
private def branchEmbedding (x : ℕ → Bool) : ℕ ↪ ↑(binaryBranchOnNat x) :=
  Set.Infinite.natEmbedding (binaryBranchOnNat x) (binaryBranchOnNat_infinite x)

private def branchIndex (x : ℕ → Bool) : ℕ → ℕ := fun n ↦
  (branchEmbedding x n).1

private theorem branchIndex_injective (x : ℕ → Bool) : Function.Injective (branchIndex x) :=
  Subtype.val_injective.comp (branchEmbedding x).injective

private theorem branchIndex_mem (x : ℕ → Bool) (n : ℕ) :
    branchIndex x n ∈ binaryBranchOnNat x :=
  (branchEmbedding x n).property

private def setEmbedding (A : Set G) (hA : A.Infinite) : ℕ ↪ ↑A :=
  Set.Infinite.natEmbedding A hA

/-- Continuum many injective sequences taking all their values in one fixed infinite set. -/
private def branchSequence (A : Set G) (hA : A.Infinite) (x : ℕ → Bool) :
    InjectiveSequence' G :=
  ⟨fun n ↦ (setEmbedding A hA (branchIndex x n) : G), by
    intro m n hmn
    apply branchIndex_injective x
    apply (setEmbedding A hA).injective
    exact Subtype.ext hmn⟩

omit [AddCommGroup G] in
private theorem branchSequence_mem (A : Set G) (hA : A.Infinite) (x : ℕ → Bool) (n : ℕ) :
    (branchSequence A hA x).1 n ∈ A :=
  (setEmbedding A hA (branchIndex x n)).property

omit [AddCommGroup G] in
private theorem branchSequence_family_injective (A : Set G) (hA : A.Infinite) :
    Function.Injective (branchSequence A hA) := by
  intro x y hseq
  by_contra hxy
  have hfinite : (binaryBranchOnNat x ∩ binaryBranchOnNat y).Finite :=
    binaryBranchOnNat_inter_finite hxy
  have hrange : Set.range (branchIndex x) ⊆ binaryBranchOnNat x ∩ binaryBranchOnNat y := by
    intro n hn
    obtain ⟨k, rfl⟩ := hn
    refine ⟨branchIndex_mem x k, ?_⟩
    have hvalue := congrArg (fun s : InjectiveSequence' G ↦ s.1 k) hseq
    have heq : branchIndex x k = branchIndex y k := by
      apply (setEmbedding A hA).injective
      exact Subtype.ext (by simpa [branchSequence] using hvalue)
    rw [heq]
    exact branchIndex_mem y k
  exact (Set.infinite_range_of_injective (branchIndex_injective x)) (hfinite.subset hrange)

/-- Encoding an embedded injective sequence in a full character package is injective. -/
private theorem embeddedCode_injective
    {H : Type} [AddCommGroup H] (C : FullCharacterPackage H)
    (e : G →+ H) (he : Function.Injective e) :
    Function.Injective (C.embeddedCode e he) := by
  intro s t hst
  have hmapped := congrArg C.codeEquiv hst
  have hfun : (fun n ↦ e (s.1 n)) = fun n ↦ e (t.1 n) := by
    exact congrArg Subtype.val (by simpa [FullCharacterPackage.embeddedCode] using hmapped)
  apply Subtype.ext
  funext n
  exact he (congrFun hfun n)

/-- Distinct injective sequences have distinct prescribed limit points in the pulled-back
character package. -/
private theorem fullCharacterPackage_limitPoint_injective (K : RationalCoordinatization G) :
    Function.Injective K.fullCharacterPackage.limitPoint := by
  intro s t hst
  let C := RationalAssembly.fullCharacterPackage
  change K.basisPreimage
      (RationalTriangularPreprocess.codeIndex
        (C.embeddedCode K.embedding K.embedding_injective s)) =
    K.basisPreimage
      (RationalTriangularPreprocess.codeIndex
        (C.embeddedCode K.embedding K.embedding_injective t)) at hst
  have hcodeIndex := K.basisPreimage_injective hst
  have hcode := RationalTriangularPreprocess.codeIndex.injective hcodeIndex
  exact embeddedCode_injective C K.embedding K.embedding_injective hcode

/-- Every infinite subset has closure of cardinality continuum in the topology constructed from
the coordinatization. -/
theorem infinite_closure_card_eq_continuum
    (K : RationalCoordinatization G) (A : Set G) (hA : A.Infinite) :
    #( ↑(@closure G K.groupTopology A)) = 𝔠 := by
  let C : FullCharacterPackage G := K.fullCharacterPackage
  let limit : (ℕ → Bool) → G := fun x ↦ C.limitPoint (branchSequence A hA x)
  have hlimit_mem (x : ℕ → Bool) : limit x ∈ @closure G K.groupTopology A := by
    letI : TopologicalSpace G := K.groupTopology
    apply mem_closure_of_tendsto (C.prepared_tendsto_limitPoint (branchSequence A hA x))
    exact Eventually.of_forall fun n ↦ branchSequence_mem A hA x _
  let limitInClosure : (ℕ → Bool) → ↑(@closure G K.groupTopology A) :=
    fun x ↦ ⟨limit x, hlimit_mem x⟩
  have hlimit_injective : Function.Injective limitInClosure := by
    intro x y hxy
    apply branchSequence_family_injective A hA
    apply fullCharacterPackage_limitPoint_injective K
    exact congrArg Subtype.val hxy
  apply le_antisymm
  · exact (Cardinal.mk_subtype_le _).trans_eq K.mk_eq_continuum
  · have hdomain : #(ℕ → Bool) = 𝔠 := by
      rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat]
      simp only [Cardinal.lift_id, Cardinal.two_power_aleph0]
    rw [← hdomain]
    exact Cardinal.mk_le_of_injective hlimit_injective

/-- Consequently every infinite closed subset has cardinality continuum. -/
theorem infinite_closed_card_eq_continuum
    (K : RationalCoordinatization G) (A : Set G) (hA : A.Infinite)
    (hclosed : @IsClosed G K.groupTopology A) : #(↑A) = 𝔠 := by
  letI : TopologicalSpace G := K.groupTopology
  simpa only [hclosed.closure_eq] using K.infinite_closure_card_eq_continuum A hA

end RationalCoordinatization

/-! ## Public form for an arbitrary torsion-free group of cardinality continuum -/

variable (G : Type) [AddCommGroup G] [IsAddTorsionFree G]

/-- The particular topology produced by the paper's construction on `G`. -/
@[reducible] def torsionFreeAbelianGroup_constructedTopology (hcard : #G = 𝔠) :
    TopologicalSpace G :=
  (RationalCoordinatization.ofCardinalityContinuum hcard).groupTopology

/-- The named constructed topology has the exact main topological properties. -/
theorem torsionFreeAbelianGroup_constructedTopology_properties (hcard : #G = 𝔠) :
    @IsTopologicalAddGroup G (torsionFreeAbelianGroup_constructedTopology G hcard) _ ∧
    @T2Space G (torsionFreeAbelianGroup_constructedTopology G hcard) ∧
    @CountablyCompactSpace G (torsionFreeAbelianGroup_constructedTopology G hcard) ∧
    (∀ (s : ℕ → G) (x : G),
      Filter.Tendsto s Filter.atTop
          (@nhds G (torsionFreeAbelianGroup_constructedTopology G hcard) x) →
        ∀ᶠ n in Filter.atTop, s n = x) := by
  let K := RationalCoordinatization.ofCardinalityContinuum (G := G) hcard
  exact ⟨K.fullCharacterPackage.initial_isTopologicalAddGroup,
    K.fullCharacterPackage.initial_t2Space,
    K.fullCharacterPackage.initial_countablyCompactSpace,
    K.fullCharacterPackage.initial_onlyEventuallyConstantConvergentSequences⟩

/-- **Proposition `prop:large-closures` of the paper.**  Every infinite subset has closure of
cardinality continuum in the named constructed topology; hence every infinite closed subset has
cardinality continuum. -/
theorem torsionFreeAbelianGroup_largeClosures (hcard : #G = 𝔠) :
    ∀ A : Set G, A.Infinite →
      #(↑(@closure G (torsionFreeAbelianGroup_constructedTopology G hcard) A)) = 𝔠 ∧
      (@IsClosed G (torsionFreeAbelianGroup_constructedTopology G hcard) A →
        #(↑A) = 𝔠) := by
  intro A hA
  let K := RationalCoordinatization.ofCardinalityContinuum (G := G) hcard
  exact ⟨K.infinite_closure_card_eq_continuum A hA,
    fun hclosed ↦ K.infinite_closed_card_eq_continuum A hA hclosed⟩

end

end Wallace
