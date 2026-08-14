import Wallace.FullMain

/-!
# Independent audit of the public theorem statements

These restatements deliberately avoid implementation aliases.  If a public theorem is weakened,
specialized to a canonical group, or acquires an extra hypothesis, this file stops compiling.
-/

open Cardinal Filter Topology

namespace Wallace

noncomputable section

private theorem paperConclusion_of_hasMainGroupTopology
    {G : Type*} [AddCommGroup G] (h : HasMainGroupTopology G) :
    ∃ topology : TopologicalSpace G,
      @IsTopologicalAddGroup G topology _ ∧
      @T2Space G topology ∧
      @CountablyCompactSpace G topology ∧
      (∀ (s : ℕ → G) (x : G),
        Tendsto s atTop (@nhds G topology x) → ∀ᶠ n in atTop, s n = x) := by
  obtain ⟨topology, _uniformity, _hcompat, _huniformGroup,
    htopologicalGroup, hT2, hcompact, _htotallyBounded, hsequences⟩ := h
  exact ⟨topology, htopologicalGroup, hT2, hcompact, hsequences⟩

/-! ## Check 0: the Section 2 coordinatization has both subgroup inclusions -/

example (G : Type) [AddCommGroup G] [IsAddTorsionFree G]
    (hcard : #G = 𝔠) :
    ∃ (embedding : G →+ RationalTriangularPreprocess.ContinuumRationalGroup)
      (preimage : TriangularPreprocess.ContinuumFreeGroup →+ G),
      Function.Injective embedding ∧
        Function.Injective preimage ∧
        embedding.comp preimage =
          RationalCoordinatization.integerCoordinateEmbedding :=
  RationalCoordinatization.exists_coordinatization hcard

/-! ## Check 1: the exact universal scope of the main theorem -/

example (G : Type) [AddCommGroup G] [IsAddTorsionFree G]
    (hcard : #G = 𝔠) :
    ∃ topology : TopologicalSpace G,
      @IsTopologicalAddGroup G topology _ ∧
      @T2Space G topology ∧
      @CountablyCompactSpace G topology ∧
      (∀ (s : ℕ → G) (x : G),
        Tendsto s atTop (@nhds G topology x) → ∀ᶠ n in atTop, s n = x) :=
  torsionFreeAbelianGroup_mainTheorem_exact G hcard

/-! ## Check 2: the stronger formal theorem has the same universal scope -/

example (G : Type) [AddCommGroup G] [IsAddTorsionFree G]
    (hcard : #G = 𝔠) : HasMainGroupTopology G :=
  torsionFreeAbelianGroup_mainTheorem G hcard

/-! ## Check 3: both presentations in the rational proposition have the printed fields -/

example :
    (∃ topology : TopologicalSpace
        RationalTriangularPreprocess.ContinuumRationalGroup,
      @IsTopologicalAddGroup
          RationalTriangularPreprocess.ContinuumRationalGroup topology _ ∧
      @T2Space RationalTriangularPreprocess.ContinuumRationalGroup topology ∧
      @CountablyCompactSpace
          RationalTriangularPreprocess.ContinuumRationalGroup topology ∧
      (∀ (s : ℕ → RationalTriangularPreprocess.ContinuumRationalGroup)
          (x : RationalTriangularPreprocess.ContinuumRationalGroup),
        Tendsto s atTop
            (@nhds RationalTriangularPreprocess.ContinuumRationalGroup topology x) →
          ∀ᶠ n in atTop, s n = x)) ∧
    (∃ topology : TopologicalSpace ℝ,
      @IsTopologicalAddGroup ℝ topology _ ∧
      @T2Space ℝ topology ∧
      @CountablyCompactSpace ℝ topology ∧
      (∀ (s : ℕ → ℝ) (x : ℝ),
        Tendsto s atTop (@nhds ℝ topology x) → ∀ᶠ n in atTop, s n = x)) := by
  exact ⟨paperConclusion_of_hasMainGroupTopology
      RationalAssembly.continuumRationalGroup_mainTheorem,
    paperConclusion_of_hasMainGroupTopology realAdditiveGroup_mainTheorem⟩

example :
    HasMainGroupTopology RationalTriangularPreprocess.ContinuumRationalGroup ∧
      HasMainGroupTopology ℝ :=
  continuumRationalGroup_and_real_mainTheorem

example : RationalTriangularPreprocess.ContinuumRationalGroup ≃+ ℝ :=
  continuumRationalGroupAddEquivReal

/-! ## Check 4: every adjective in the printed Wallace corollary is in the proposition -/

example :
    ∃ (S : Type) (topology : TopologicalSpace S) (monoid : AddCommMonoid S),
      @ContinuousAdd S topology monoid.toAdd ∧
      @IsCancelAdd S monoid.toAdd ∧
      @T2Space S topology ∧
      @T35Space S topology ∧
      @CountablyCompactSpace S topology ∧
      ∃ x : S, ¬ @IsAddUnit S monoid.toAddMonoid x := by
  obtain ⟨S, topology, monoid, hT35, hwallace⟩ :=
    commutativeTychonoffWallaceCounterexampleExists
  exact ⟨S, topology, monoid, hwallace.1, hwallace.2.1,
    hwallace.2.2.1, hT35, hwallace.2.2.2.1, hwallace.2.2.2.2⟩

/-! ## Check 5: named specializations advertised in the paper remain available -/

example :
    ∃ topology : TopologicalSpace (ℕ → ℤ),
      @IsTopologicalAddGroup (ℕ → ℤ) topology _ ∧
      @T2Space (ℕ → ℤ) topology ∧
      @CountablyCompactSpace (ℕ → ℤ) topology ∧
      (∀ (s : ℕ → (ℕ → ℤ)) (x : ℕ → ℤ),
        Tendsto s atTop (@nhds (ℕ → ℤ) topology x) →
          ∀ᶠ n in atTop, s n = x) :=
  paperConclusion_of_hasMainGroupTopology baerSpeckerGroup_mainTheorem

example :
    ∃ topology : TopologicalSpace TriangularPreprocess.ContinuumFreeGroup,
      @IsTopologicalAddGroup TriangularPreprocess.ContinuumFreeGroup topology _ ∧
      @T2Space TriangularPreprocess.ContinuumFreeGroup topology ∧
      @CountablyCompactSpace TriangularPreprocess.ContinuumFreeGroup topology ∧
      (∀ (s : ℕ → TriangularPreprocess.ContinuumFreeGroup)
          (x : TriangularPreprocess.ContinuumFreeGroup),
        Tendsto s atTop
            (@nhds TriangularPreprocess.ContinuumFreeGroup topology x) →
          ∀ᶠ n in atTop, s n = x) :=
  paperConclusion_of_hasMainGroupTopology continuumFreeAbelianGroup_mainTheorem

/-! ## Check 6: the internal large-closures consequence from Section 10 -/

example (G : Type) [AddCommGroup G] [IsAddTorsionFree G]
    (hcard : #G = 𝔠) :
    ∀ A : Set G, A.Infinite →
      #(↑(@closure G (torsionFreeAbelianGroup_constructedTopology G hcard) A)) = 𝔠 ∧
      (@IsClosed G (torsionFreeAbelianGroup_constructedTopology G hcard) A →
        #(↑A) = 𝔠) :=
  torsionFreeAbelianGroup_largeClosures G hcard

/-! ## Check 7: every field in the internal suitable-sets consequence from Section 10 -/

example :
    ∃ (G : Type) (group : AddCommGroup G) (topology : TopologicalSpace G),
      @IsTopologicalAddGroup G topology group.toAddGroup ∧
      @T2Space G topology ∧
      @CountablyCompactSpace G topology ∧
      Infinite G ∧
      (∃ g : G,
        @Dense G topology
          (@AddSubgroup.zmultiples G group.toAddGroup g : Set G)) ∧
      (∀ (s : ℕ → G) (x : G),
        Tendsto s atTop (@nhds G topology x) → ∀ᶠ n in atTop, s n = x) ∧
      (∀ S : Set G,
        (@IsDiscrete G topology S ∧
          @IsClosed G topology
            (S ∪ {@Zero.zero G group.toAddGroup.toAddMonoid.toZero}) ∧
          @Dense G topology
            (@AddSubgroup.closure G group.toAddGroup S : Set G)) →
          S.Finite) := by
  simpa only [SuitableSetsConclusion, IsMonothetic,
    HasNoNontrivialConvergentSequences, IsSuitableSet] using suitableSets_proposition

#check torsionFreeAbelianGroup_mainTheorem
#check torsionFreeAbelianGroup_mainTheorem_exact
#check RationalCoordinatization.exists_coordinatization
#check continuumRationalGroupAddEquivReal
#check RationalAssembly.continuumRationalGroup_mainTheorem
#check realAdditiveGroup_mainTheorem
#check continuumRationalGroup_and_real_mainTheorem
#check baerSpeckerGroup_mainTheorem
#check continuumFreeAbelianGroup_mainTheorem
#check commutativeTychonoffWallaceCounterexampleExists
#check torsionFreeAbelianGroup_largeClosures
#check suitableSets_proposition

#print CommutativeTychonoffWallaceCounterexampleExists
#print SuitableSetsConclusion

end

end Wallace
