import Wallace.StatementAudit
import Mathlib.Util.AssertNoSorry

/-!
This file is an executable trust audit.  Running

`lake env lean Wallace/Audit.lean`

checks that the declarations below contain no `sorry` and use no axioms beyond the three
standard trusted foundations accepted by this project.  It then prints the axiom lists of the public conclusions for
human inspection.  In particular, the audit covers the paper's main intermediate steps, the
countably compact groups, the exclusion of nontrivial convergent sequences, the compatible
totally bounded uniform group structure, and the Wallace semigroup.
-/

open Lean Meta Elab Command

/-- Fail the audit unless `n` uses only the standard axioms accepted by this project.  Since
`sorryAx` is not in the whitelist, this also rejects every declaration containing `sorry` in
its transitive dependency graph. -/
elab "audit_decl " n:ident : command => do
  let name ← liftCoreM <| Lean.Elab.realizeGlobalConstNoOverloadWithInfo n
  let axioms ← Lean.collectAxioms name
  let allowed : NameSet := ({} : NameSet)
    |>.insert ``propext
    |>.insert ``Classical.choice
    |>.insert ``Quot.sound
  for axiomName in axioms do
    unless allowed.contains axiomName do
      throwError "{n} depends on the unexpected axiom '{axiomName}'"
  logInfo m!"AUDIT OK: {name} — no sorry; only allowed standard axioms"

/-! ## Paper Sections 3--7: mathematical construction -/

audit_decl Wallace.exists_uniform_frequency_set
audit_decl Wallace.exists_uniform_kronecker_bound
audit_decl Wallace.FiniteCombinatorics.bounded_deletion
audit_decl Wallace.exists_one_fusion_step
audit_decl Wallace.FusionSchedule.kroneckerBound_spec
audit_decl Wallace.TriangularPreprocess.blockPositions_card
audit_decl Wallace.TriangularPreprocess.blockPositions_disjoint
audit_decl Wallace.TriangularPreprocess.iUnion_blockPositions
audit_decl Wallace.TriangularPreprocess.triangular_block_preprocess
audit_decl Wallace.ConcreteData.differenceBlock_card
audit_decl Wallace.RationalData.differenceBlock_card
audit_decl Wallace.BlockSystem.retainedBlocks_mem_densityFilter_ofBlockPositions
audit_decl Wallace.LocalFusion.FusionRun.norm_limitCharacter_le_of_mem_retained
audit_decl Wallace.ConcreteFusionRun.hasLocalSeparatingCharacters
audit_decl Wallace.TransfiniteExtension.globalCharacter_admissible
audit_decl Wallace.RationalFusionRun.localRunCertificate
audit_decl Wallace.RationalTransfiniteExtension.globalCharacter_admissible

/-! ## Paper Section 2: torsion-free coordinatization and transport -/

audit_decl Wallace.RationalCoordinatization.mk_divisibleHull
audit_decl Wallace.RationalCoordinatization.rank_divisibleHull
audit_decl Wallace.RationalCoordinatization.canonicalEmbedding_basisNumerator
audit_decl Wallace.RationalCoordinatization.ofCardinalityContinuum
audit_decl Wallace.RationalCoordinatization.integerCoordinateEmbedding_injective
audit_decl Wallace.RationalCoordinatization.embedding_integerCoordinatePreimage
audit_decl Wallace.RationalCoordinatization.integerCoordinatePreimage_injective
audit_decl Wallace.RationalCoordinatization.exists_coordinatization
audit_decl Wallace.FullCharacterPackage.pullback
audit_decl Wallace.RationalCoordinatization.fullCharacterPackage

/-! ## Paper Sections 8--9: topology and public conclusions -/

audit_decl Wallace.SeparationPackage.hasNonzeroLimitProperty
audit_decl Wallace.SeparationPackage.initial_countablyCompactSpace
audit_decl Wallace.SeparationPackage.initial_onlyEventuallyConstantConvergentSequences
audit_decl Wallace.SeparationPackage.initial_isUniformAddGroup
audit_decl Wallace.continuumFreeAbelianGroup_mainTheorem
audit_decl Wallace.continuumFreeAbelianGroup_mainTheorem_explicit
audit_decl Wallace.RationalAssembly.fullCharacterPackage
audit_decl Wallace.RationalAssembly.continuumRationalGroup_mainTheorem
audit_decl Wallace.torsionFreeAbelianGroup_mainTheorem
audit_decl Wallace.torsionFreeAbelianGroup_mainTheorem_exact
audit_decl Wallace.baerSpeckerGroup_mainTheorem
audit_decl Wallace.continuumRationalGroupLinearEquivReal
audit_decl Wallace.realAdditiveGroup_mainTheorem
audit_decl Wallace.FullCharacterPackage.initial_t35Space
audit_decl Wallace.continuumFreeGroup_positiveCone_isWallace
audit_decl Wallace.wallaceCounterexampleExists
audit_decl Wallace.continuumPositiveCone_isCommutativeTychonoffWallace
audit_decl Wallace.commutativeTychonoffWallaceCounterexampleExists
audit_decl Wallace.RationalCoordinatization.infinite_closure_card_eq_continuum
audit_decl Wallace.RationalCoordinatization.infinite_closed_card_eq_continuum
audit_decl Wallace.torsionFreeAbelianGroup_constructedTopology_properties
audit_decl Wallace.torsionFreeAbelianGroup_largeClosures
audit_decl Wallace.exists_injective_sequence_tendsto_zero_of_infinite_discrete
audit_decl Wallace.suitableSet_finite
audit_decl Wallace.topologicalClosure_zmultiples_isMonothetic
audit_decl Wallace.HasNoNontrivialConvergentSequences.subtype
audit_decl Wallace.suitableSets_proposition

/-! These lines are deliberately kept as ordinary `#print axioms` commands: a beginner can
compare their output with the expected list documented in `README.md`. -/

#print axioms Wallace.torsionFreeAbelianGroup_mainTheorem
#print axioms Wallace.torsionFreeAbelianGroup_mainTheorem_exact
#print axioms Wallace.continuumFreeAbelianGroup_mainTheorem
#print axioms Wallace.continuumFreeAbelianGroup_mainTheorem_explicit
#print axioms Wallace.RationalAssembly.continuumRationalGroup_mainTheorem
#print axioms Wallace.realAdditiveGroup_mainTheorem
#print axioms Wallace.continuumFreeGroup_positiveCone_isWallace
#print axioms Wallace.wallaceCounterexampleExists
#print axioms Wallace.commutativeTychonoffWallaceCounterexampleExists
#print axioms Wallace.torsionFreeAbelianGroup_largeClosures
#print axioms Wallace.suitableSets_proposition
