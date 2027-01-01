/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeStrictDisk
import OriginalAngularBoundarySources

/-! # Circle mean for strict disk tests -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Use the same disk data in every rotated frame. The two directions
are real coordinate vectors in that frame. -/
def nativeStrictCircleContract : Prop :=
  ∀ g : ℂ → ℝ, ContinuousOn g (Metric.closedBall 0 1) →
    (∀ a : ℂ, ‖a‖ = 1 →
      let u := fun z => g (a * z)
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ContDiffAt ℝ 2 u z ∧
        0 < fderiv ℝ (fderiv ℝ u) z 1 1 +
          fderiv ℝ (fderiv ℝ u) z Complex.I Complex.I) →
    g 0 ≤ Real.circleAverage g 0 1

open Metric

/-- Every rotated test lies in the same convex family. -/
theorem native_strict_circle : nativeStrictCircleContract := by
  intro g hg h
  obtain ⟨hc, hm⟩ := native_strict_disk
  apply native_rotation_mean g (hg.mono sphere_subset_closedBall) nativeStrictDiskData hc hm
  intro a ha
  let u := fun z => g (a * z)
  have hu : ContinuousOn u (closedBall (0 : ℂ) 1) := by
    apply hg.comp (continuous_const.mul continuous_id).continuousOn
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz ⊢
    change ‖a * z‖ ≤ 1
    rwa [norm_mul, ha, one_mul]
  let f : C(↥(sphere (0 : ℂ) 1), ℝ) :=
    ⟨fun z => u z.val - u 0, ((hu.mono sphere_subset_closedBall).domRestrict).sub
      continuous_const⟩
  refine ⟨f, ⟨u, hu, h a ha, fun _ => rfl⟩, ?_⟩
  intro z
  change g (a * z.val) - g (a * 0) = _
  rw [mul_zero]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_strict_circle))

end DifferentialGeometry.PDE.RicciFlow
end
