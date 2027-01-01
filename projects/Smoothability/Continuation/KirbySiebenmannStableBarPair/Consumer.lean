import Continuation.KirbySiebenmannStableBarPair.All

/-! Detect vanishing of the actual stable tangent class on a homeomorphic fundamental cycle. -/
noncomputable section
open CategoryTheory DifferentialGeometry.Topology IndexTheory.Donaldson
open Smoothability Smoothability.TopologicalHomeomorphismFamily
local notation "F₂" => ZMod 2
local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)
variable {M P : Type} [TopologicalSpace M] [TopologicalSpace P] [CompactSpace M] [CompactSpace P]
  [T2Space M] [T2Space P] [ChartedSpace Model4 M] [ChartedSpace Model4 P] [SimplyConnectedSpace M]

example (e : M ≃ₜ P) (b : (SSet.toTop.obj (stableTopBar Model4)).singularCohomology R₂ F₂ R₂ 4)
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u) :
    stableTangentClassNumber b (integralSingularHomologyMap 4 (ContinuousMap.ofClass e) u) = 0 ↔
      stableTangentClassifierPullback M 4 b = 0 :=
  (congrArg (fun z : F₂ => z = 0)
    (tangentClassNumber_homeomorph (stableBarRestriction Model4 0 4 b) e u).symm).to_iff.trans
      (stableTangentClassNumber_zero_iff b u hu)
