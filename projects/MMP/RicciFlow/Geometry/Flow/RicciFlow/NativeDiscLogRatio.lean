/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLogSum

/-! # The Levi form of a normalized logarithmic ratio -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- The normalizing constant and the degree occur in different
places. Only the degree contributes to curvature. -/
def nativeDiscLogRatioContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s t q : E → ℝ) (p : E) (C κ : ℝ) (d : ℕ), 0 < C →
    ContDiffAt ℝ 2 (Real.log ∘ s) p → ContDiffAt ℝ 2 (Real.log ∘ t) p →
    (∀ᶠ y in 𝓝 p, 0 < s y ∧ 0 < t y ∧ q y = s y / (C * t y ^ d)) →
    let B := fun y => κ * Real.log (q y)
    ContDiffAt ℝ 2 B p ∧
    ∀ v, nativeDiscLevi B p v = κ * (nativeDiscLevi (Real.log ∘ s) p v -
      d * nativeDiscLevi (Real.log ∘ t) p v)

/-- Split off the base potential and the constant in a
neighborhood before taking the two real derivatives. -/
theorem native_disc_log_ratio : nativeDiscLogRatioContract := by
  intro E _ _ s t q p C κ d hC hs ht hq B
  let u := fun y => (Real.log ∘ s) y + (-(d : ℝ)) * (Real.log ∘ t) y + -Real.log C
  obtain ⟨hu, hv⟩ := native_disc_affine_levi (Real.log ∘ s) (Real.log ∘ t)
    p (-(d : ℝ)) (-Real.log C) hs ht
  let U := fun y => u y + (κ - 1) * u y + 0
  obtain ⟨hc, hd⟩ := native_disc_affine_levi u u p (κ - 1) 0 hu hu
  have he : B =ᶠ[𝓝 p] U := by
    filter_upwards [hq] with y hy
    obtain ⟨h, h', hy⟩ := hy
    unfold B U u
    simp only [Function.comp_apply, hy, Real.log_div h.ne' (by positivity : C * t y ^ d ≠ 0),
      Real.log_mul hC.ne' (pow_pos h' d).ne', Real.log_pow]
    ring
  refine ⟨hc.congr_of_eventuallyEq he, ?_⟩
  intro v
  have hx : nativeDiscLevi B p v = nativeDiscLevi U p v := by
    unfold nativeDiscLevi
    rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq]
  have hu' : nativeDiscLevi u p v = nativeDiscLevi (Real.log ∘ s) p v +
      (-(d : ℝ)) * nativeDiscLevi (Real.log ∘ t) p v := hv v
  rw [hx, hd v, hu']
  ring

end DifferentialGeometry.PDE.RicciFlow
end
