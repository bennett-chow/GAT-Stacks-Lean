/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.CurveEnergy

/-! A pointwise speed bound controls squared Riemannian displacement
in either time direction. -/

noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff

namespace RicciFlow.Geometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual squared displacement is bounded by the squared time gap
times any uniform squared-speed bound on the intervening interval. -/
theorem riemannianEDistOf_sq_le_of_speed_bound
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {s t B : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (uIcc s t))
    (hB : ∀ r ∈ uIcc s t, g.inner (γ r)
      (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)) ≤ B) :
    (riemannianEDistOf g (γ s) (γ t)).toReal ^ 2 ≤ (t - s) ^ 2 * B := by
  have hE := integrableOn_inner_mfderiv_self_of_contMDiffOn g hγ
  have hbound := riemannianEDistOf_toReal_sq_le_curveEnergy_of_mem_Icc g hγ
    (left_mem_uIcc : s ∈ uIcc s t) (right_mem_uIcc : t ∈ uIcc s t)
  have hab : min s t ≤ max s t := min_le_max
  have hi : IntervalIntegrable (fun r => g.inner (γ r)
      (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)))
      volume (min s t) (max s t) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hE
  have he : curveEnergy g γ (min s t) (max s t) ≤ (max s t - min s t) * B := by
    calc
      _ ≤ ∫ _ in (min s t)..(max s t), B :=
        intervalIntegral.integral_mono_on hab hi intervalIntegrable_const hB
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]
  have hd : (max s t - min s t) ^ 2 = (t - s) ^ 2 := by
    rcases le_total s t with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]
      ring
  calc
    _ ≤ (max s t - min s t) * curveEnergy g γ (min s t) (max s t) := hbound
    _ ≤ (max s t - min s t) * ((max s t - min s t) * B) :=
      mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hab)
    _ = (t - s) ^ 2 * B := by rw [← mul_assoc, ← pow_two, hd]

end RicciFlow.Geometry
