import Continuation.KirbySiebenmannStableBarPair.Tangent
import Continuation.KirbySiebenmannClassifierNaturality.Evaluation

/-! Stable bar classes evaluated on the fundamental cycle of the original topological manifold. -/
noncomputable section
open CategoryTheory DifferentialGeometry.Topology IndexTheory.Donaldson
namespace Smoothability
open TopologicalHomeomorphismFamily
local notation "F₂" => ZMod 2
local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)
variable {M P : Type} [TopologicalSpace M] [TopologicalSpace P] [CompactSpace M] [CompactSpace P]
  [T2Space M] [T2Space P] [ChartedSpace Model4 M] [ChartedSpace Model4 P]

theorem stableTangentClassifierPullback_homeomorph (e : M ≃ₜ P) (d : ℕ) :
    stableTangentClassifierPullback M d =
      stableTangentClassifierPullback P d ≫ TopCat.singularCohomologyMap (classifierBaseHom e) d :=
  (congrArg (stableBarRestriction Model4 0 d ≫ ·) (tangentClassifierPullback_homeomorph e d)).trans
    (Category.assoc _ _ _).symm

/-- Evaluate the stable tangent pullback on the given original integral class. -/
def stableTangentClassNumber
    (b : (SSet.toTop.obj (stableTopBar Model4)).singularCohomology R₂ F₂ R₂ 4)
    (u : integralSingularHomology 4 M) : F₂ :=
  tangentClassNumber (stableBarRestriction Model4 0 4 b) u

theorem stableTangentClassNumber_zero_iff [SimplyConnectedSpace M]
    (b : (SSet.toTop.obj (stableTopBar Model4)).singularCohomology R₂ F₂ R₂ 4)
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u) :
    stableTangentClassNumber b u = 0 ↔ stableTangentClassifierPullback M 4 b = 0 :=
  tangentClassNumber_zero_iff _ u hu

end Smoothability
