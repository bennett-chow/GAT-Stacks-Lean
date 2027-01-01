import Continuation.KirbySiebenmannClassifierNaturality.Intrinsic
import Smoothability.Topology.FourManifoldTopEvaluation
import Smoothability.Topology.ModTwoNaturality

/-! Characteristic numbers on the original topological tangent bundle. -/
noncomputable section
open CategoryTheory DifferentialGeometry.Topology IndexTheory.Donaldson
namespace Smoothability
open TopologicalHomeomorphismFamily
local notation "F₂" => ZMod 2
local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)
variable {M P : Type} [TopologicalSpace M] [TopologicalSpace P] [T2Space M] [T2Space P]
  [CompactSpace M] [CompactSpace P] [ChartedSpace Model4 M] [ChartedSpace Model4 P]
  (b : (SSet.toTop.obj (topBar Model4)).singularCohomology R₂ F₂ R₂ 4)

/-- Evaluate a supplied bar class on the mod-two image of the original integral cycle. -/
def tangentClassNumber (u : integralSingularHomology 4 M) : F₂ :=
  singularModuleEvaluation F₂ 4 (tangentClassifierPullback M 4 b) (integralHomologyModTwoMap M 4 u)

theorem tangentClassNumber_neg (u : integralSingularHomology 4 M) :
    tangentClassNumber b (-u) = tangentClassNumber b u := by
  unfold tangentClassNumber
  rw [map_neg, map_neg, CharTwo.neg_eq]

theorem tangentClassNumber_homeomorph (e : M ≃ₜ P) (u : integralSingularHomology 4 M) :
    tangentClassNumber b u =
      tangentClassNumber b (integralSingularHomologyMap 4 (ContinuousMap.ofClass e) u) := by
  unfold tangentClassNumber
  rw [tangentClassifierPullback_homeomorph e, ConcreteCategory.comp_apply,
    integralHomologyModTwoMap_naturality]
  exact singularModuleEvaluation_natural F₂ 4 (ContinuousMap.ofClass e) _ _

/-- On the actual fundamental cycle evaluation detects the entire degree-four tangent class. -/
theorem tangentClassNumber_zero_iff [SimplyConnectedSpace M] (u : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) :
    tangentClassNumber b u = 0 ↔ tangentClassifierPullback M 4 b = 0 := by
  rw [tangentClassNumber, ← modTwoTopEvaluationEquiv_singularEvaluation M u hu]
  exact (modTwoTopEvaluationEquiv M u hu).map_eq_zero_iff

end Smoothability
