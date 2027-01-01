/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.JonesBeta
import HarmonicMaps.Geometry.JonesBetaScaling

/-!
# Measure and radius comparison of the actual Jones number

The actual affine-plane infimum is monotone in its measure. Same-center
radius comparison retains exponent k+2 and infinite values.
-/

open Set Metric MeasureTheory
open scoped ENNReal NNReal
noncomputable section

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- The actual affine-plane infimum is monotone in the measure, including
infinite values and without any finite-dimensional ambient-space premise. -/
theorem Measure.jonesBetaSq_mono_measure {μ ν : Measure E} (hμν : μ ≤ ν)
    (k : ℕ) (x : E) (r : ℝ) : μ.jonesBetaSq k x r ≤ ν.jonesBetaSq k x r := by
  unfold Measure.jonesBetaSq
  apply mul_le_mul_right
  refine iInf_mono fun _ => iInf_mono fun _ => iInf_mono fun _ => iInf_mono fun _ => ?_
  exact lintegral_mono' (Measure.restrict_mono_measure hμν _) le_rfl

/-- Same-center radius comparison for the squared Jones number. The exponent
is `k+2` because the existing definition is beta squared. The measure and the
affine infimum may be infinite; the only cancelled factors are positive finite
radius factors. -/
theorem Measure.jonesBetaSq_le_of_radius_le (μ : Measure E) (k : ℕ) (x : E)
    {s R : ℝ} (hs : 0 < s) (hsR : s ≤ R) :
    μ.jonesBetaSq k x s ≤ ENNReal.ofReal (R / s) ^ (k + 2) *
      μ.jonesBetaSq k x R := by
  let F (r : ℝ) : ℝ≥0∞ :=
    ⨅ (Q : AffineSubspace ℝ E) (_ : (Q : Set E).Nonempty)
      (_ : FiniteDimensional ℝ Q.direction) (_ : Module.finrank ℝ Q.direction = k),
        ∫⁻ y in ball x r, ENNReal.ofReal (infDist y (Q : Set E) ^ 2) ∂μ
  have hmono : F s ≤ F R := by
    exact iInf_mono fun _ => iInf_mono fun _ => iInf_mono fun _ =>
      iInf_mono fun _ => lintegral_mono_set (ball_subset_ball hsR)
  have hR : 0 < R := hs.trans_le hsR
  have hR0 : ENNReal.ofReal R ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hR
  have hcoeff : ENNReal.ofReal (R / s) ^ (k + 2) *
      (ENNReal.ofReal R)⁻¹ ^ (k + 2) = (ENNReal.ofReal s)⁻¹ ^ (k + 2) := by
    rw [← mul_pow, ENNReal.ofReal_div_of_pos hs, div_eq_mul_inv, mul_right_comm,
      ENNReal.mul_inv_cancel hR0 ENNReal.ofReal_ne_top, one_mul]
  change (ENNReal.ofReal s)⁻¹ ^ (k + 2) * F s ≤
    ENNReal.ofReal (R / s) ^ (k + 2) * ((ENNReal.ofReal R)⁻¹ ^ (k + 2) * F R)
  calc
    (ENNReal.ofReal s)⁻¹ ^ (k + 2) * F s ≤
        (ENNReal.ofReal s)⁻¹ ^ (k + 2) * F R := mul_le_mul_right hmono _
    _ = ENNReal.ofReal (R / s) ^ (k + 2) *
        ((ENNReal.ofReal R)⁻¹ ^ (k + 2) * F R) := by rw [← mul_assoc, hcoeff]


end MeasureTheory
