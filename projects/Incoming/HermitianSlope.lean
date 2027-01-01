/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of local frame curvatures.
-/
import ClassCurvature

/-! # The curvature test uses only the weights on their own patches

Near a point lying in a given patch the two pullbacks of its log weight
agree. The same patch therefore works for every pair of tangent vectors.
-/

open Filter Manifold ComplexManifold CategoryTheory AlgebraicGeometry
open DifferentialGeometry.PDE.RicciFlow ComplexManifold.PotentialCurrent
open FCapacityReferenceVolumeRicciProof FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} {κ : Type*}
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]

/-- Replacing each weight by a function agreeing on its patch leaves
the slope test unchanged. Values assigned elsewhere are immaterial. -/
theorem frame_slope_congr {r : V → (Sℂ ⟶ X)} {U : κ → X.Opens}
    {S H : κ → (Sℂ ⟶ X) → ℝ}
    (hr : Continuous (fun v => r v (IsLocalRing.closedPoint ℂ)))
    (he : ∀ j v, r v (IsLocalRing.closedPoint ℂ) ∈ U j → S j (r v) = H j (r v))
    (ℓ : ℕ) (χ : Form F V 2) :
    FrameSlope r U S ℓ χ ↔ FrameSlope r U H ℓ χ := by
  unfold FrameSlope
  refine forall_congr' fun v => exists_congr fun j => and_congr_right fun hj => ?_
  have h : (fun y => Real.log (S j (r y))) =ᶠ[𝓝 v] (fun y => Real.log (H j (r y))) := by
    filter_upwards [hr.continuousAt.eventually ((U j).isOpen.eventually_mem hj)] with y hy
    exact congrArg Real.log (he j y hy)
  refine forall_congr' fun u => forall_congr' fun w => ?_
  rw [localDdc_congr h u w]

end MMPCheck
