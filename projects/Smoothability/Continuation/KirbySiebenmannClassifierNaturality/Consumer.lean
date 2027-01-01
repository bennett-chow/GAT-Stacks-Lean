import Continuation.KirbySiebenmannClassifierNaturality.All

/-! Transport a characteristic number along a homeomorphism that reverses the supplied cycle. -/
noncomputable section
open CategoryTheory DifferentialGeometry.Topology IndexTheory.Donaldson
open Smoothability Smoothability.TopologicalHomeomorphismFamily
local notation "F₂" => ZMod 2
local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)
variable {M P : Type} [TopologicalSpace M] [TopologicalSpace P] [CompactSpace M] [CompactSpace P]
  [T2Space M] [T2Space P] [ChartedSpace Model4 M] [ChartedSpace Model4 P]

example (e : M ≃ₜ P) (u : integralSingularHomology 4 M) (v : integralSingularHomology 4 P)
    (he : integralSingularHomologyMap 4 (ContinuousMap.ofClass e) u = -v)
    (b : (SSet.toTop.obj (topBar Model4)).singularCohomology R₂ F₂ R₂ 4) :
    tangentClassNumber b u = tangentClassNumber b v := by
  rw [tangentClassNumber_homeomorph b e u, he, tangentClassNumber_neg]
