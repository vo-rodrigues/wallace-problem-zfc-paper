import Wallace.Main
import Wallace.RationalAssembly
import Wallace.GeneralMain
import Wallace.RealMain
import Wallace.TychonoffWallace
import Wallace.LargeClosures
import Wallace.SuitableSets

/-!
# Public entry point for the unconditional results

Importing this module exposes the exact general theorem for every torsion-free Abelian group of
cardinality continuum, the free, rational, real, and Baer--Specker specializations, and the
commutative Tychonoff Wallace-semigroup corollary.  It also exposes the internal Section 10
propositions on large closures and suitable sets.

Principal declarations:

* `Wallace.torsionFreeAbelianGroup_mainTheorem`;
* `Wallace.torsionFreeAbelianGroup_mainTheorem_exact`;
* `Wallace.continuumFreeAbelianGroup_mainTheorem`;
* `Wallace.RationalAssembly.continuumRationalGroup_mainTheorem`;
* `Wallace.realAdditiveGroup_mainTheorem`;
* `Wallace.baerSpeckerGroup_mainTheorem`;
* `Wallace.commutativeTychonoffWallaceCounterexampleExists`;
* `Wallace.torsionFreeAbelianGroup_largeClosures`;
* `Wallace.suitableSets_proposition`.
-/
