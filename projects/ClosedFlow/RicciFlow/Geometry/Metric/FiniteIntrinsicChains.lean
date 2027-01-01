/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.InterpolationBounds

/-! # Short finite intrinsic chains in a closed connected manifold

Subdivision of an actual minimizing geodesic supplies a prescribed number of
hops. The strict hop bound uses the full intrinsic Riemannian distance, with
no ambient metric or supplied path.
-/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Geometry.Metric
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] [PreconnectedSpace M]

/-- Every point in the intrinsic D·R ball is reached in m hops of length
strictly less than R/20, provided m>20D. -/
theorem exists_short_intrinsic_chain
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (q z : M)
    {D R : ℝ} (hD : 0 < D) (hR : 0 < R)
    (hz : riemannianEDistOf g q z < ENNReal.ofReal (D * R))
    (m : ℕ) (hm : 20 * D < (m : ℝ)) :
    ∃ x : ℕ → M, x 0 = q ∧ x m = z ∧
      ∀ k < m, riemannianEDistOf g (x k) (x (k + 1)) < ENNReal.ofReal (R / 20) := by
  have hmpos : 0 < (m : ℝ) := (mul_pos (by norm_num) hD).trans hm
  have hmf : (m : ℝ) ≠ 0 := hmpos.ne'
  have hzfinite : riemannianEDistOf g q z ≠ ⊤ := ne_top_of_lt hz
  let x (k : ℕ) := DifferentialGeometry.Geometry.geodesicInterpolation g q z ((k : ℝ) / m)
  refine ⟨x, ?_, ?_, ?_⟩
  · simpa only [x, Nat.cast_zero, zero_div] using
      (DifferentialGeometry.Geometry.geodesicInterpolation_spec g).1 q z
  · simpa only [x, div_self hmf] using
      (DifferentialGeometry.Geometry.geodesicInterpolation_spec g).2.1 q z hzfinite
  · intro k hk
    have hkreal : (k : ℝ) < m := by exact_mod_cast hk
    have hksucc : ((k + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt hk
    have htime (l : ℕ) (hl : (l : ℝ) ≤ m) : (l : ℝ) / m ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hmpos.le, (div_le_one hmpos).mpr hl⟩
    have heq := DifferentialGeometry.Geometry.riemannianEDistOf_geodesicInterpolation g
      hzfinite (htime k hkreal.le) (htime (k + 1) hksucc)
    have hgap : |(k : ℝ) / m - ((k + 1 : ℕ) : ℝ) / m| = (m : ℝ)⁻¹ := by
      push_cast
      rw [← sub_div, show (k : ℝ) - (k + 1) = -1 by ring, neg_div, abs_neg,
        abs_of_pos (div_pos (by norm_num) hmpos), one_div]
    change riemannianEDistOf g
      (DifferentialGeometry.Geometry.geodesicInterpolation g q z ((k : ℝ) / m))
      (DifferentialGeometry.Geometry.geodesicInterpolation g q z (((k + 1 : ℕ) : ℝ) / m)) < _
    rw [heq, hgap]
    have hlt := ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr (inv_pos.mpr hmpos)).ne'
      ENNReal.ofReal_ne_top hz
    calc
      ENNReal.ofReal (m : ℝ)⁻¹ * riemannianEDistOf g q z =
          riemannianEDistOf g q z * ENNReal.ofReal (m : ℝ)⁻¹ := mul_comm _ _
      _ < ENNReal.ofReal (D * R) * ENNReal.ofReal (m : ℝ)⁻¹ := hlt
      _ = ENNReal.ofReal ((D * R) * (m : ℝ)⁻¹) :=
        (ENNReal.ofReal_mul (mul_nonneg hD.le hR.le)).symm
      _ ≤ ENNReal.ofReal (R / 20) := by
        apply ENNReal.ofReal_le_ofReal
        have hsmall : D / (m : ℝ) < 1 / 20 := (div_lt_iff₀ hmpos).mpr (by linarith only [hm])
        calc
          (D * R) * (m : ℝ)⁻¹ = (D / m) * R := by ring
          _ ≤ (1 / 20) * R := mul_le_mul_of_nonneg_right hsmall.le hR.le
          _ = R / 20 := by ring

end RicciFlow.Geometry.Metric
