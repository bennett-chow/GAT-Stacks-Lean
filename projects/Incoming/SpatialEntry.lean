/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu restart argument.
-/
import ScalarPlane
import RicciFlow.Analysis.Elliptic.PrescribedCharts

/-! # The prescribed spatial entry in the outgoing block

Use the same real plane operator as for the incoming weak current. The
profile is extended smoothly outside the smaller patch. Only its germ
at the test support enters the computation.
-/

open MeasureTheory
open scoped ContDiff

namespace MMPCheck

/-- Distributional identity in the exact normalization of the outgoing
weak slope estimate. The chart formula is only needed on the test support. -/
theorem spatial_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    (J : E → E) (v : E) {F β g φ : E → ℝ}
    (hf : ContDiff ℝ ∞ F) (hb : Continuous β) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ)
    (eq : ∀ y ∈ tsupport φ, g y = β y +
      (fderiv ℝ (fderiv ℝ F) y v v + fderiv ℝ (fderiv ℝ F) y (J v) (J v)) / 2) :
    (∫ y, φ y * β y ∂μ) + (∫ y, Real.spatialWeight J φ v y * F y ∂μ) =
      ∫ y, φ y * g y ∂μ := by
  have swap : (∫ y, Real.spatialWeight J φ v y * F y ∂μ) =
      ∫ y, φ y * (scalarPlane v (J v) F y / 2) ∂μ := by
    calc
      _ = ∫ y, F y * scalarPlane v (J v) φ y / 2 ∂μ := by
        apply integral_congr_ae
        exact ae_of_all _ fun y => show scalarPlane v (J v) φ y / 2 * F y =
          F y * scalarPlane v (J v) φ y / 2 by ring
      _ = (∫ y, scalarPlane v (J v) F y * φ y ∂μ) / 2 := by
        rw [integral_div, scalarPlane_parts hf hφ hc]
      _ = _ := by
        rw [← integral_div]
        apply integral_congr_ae
        exact ae_of_all _ fun _ => by ring
  have i₁ : Integrable (fun y => φ y * β y) μ :=
    (hφ.continuous.mul hb).integrable_of_hasCompactSupport hc.mul_right
  have i₂ : Integrable (fun y => φ y * (scalarPlane v (J v) F y / 2)) μ :=
    (hφ.continuous.mul ((scalarPlane_smooth hf _ _).continuous.div_const 2)
      ).integrable_of_hasCompactSupport hc.mul_right
  rw [swap, ← integral_add i₁ i₂]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  change φ y * β y + φ y * (scalarPlane v (J v) F y / 2) = φ y * g y
  by_cases hy : y ∈ tsupport φ
  · rw [eq y hy, scalarPlane_hessian hf]
    ring
  rw [image_eq_zero_of_notMem_tsupport hy]
  simp

end MMPCheck
