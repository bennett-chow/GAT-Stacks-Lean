/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.GaussianLineFourier
import RicciFlow.Bamler.MetricFlow.ForwardHeat

/-! # Bounded Fourier heat flows from an actual Gaussian coordinate law -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Bamler Bamler.MetricFlow
open scoped ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {I : Set ℝ} (F : MetricFlow.{u} I)

/-- Exact Gaussian transition marginals produce genuine forward heat flows for
every real cosine frequency and phase. No unbounded moment is assumed. -/
def gaussianLineCosHeatFlow (b : ∀ t, F.Slice t → ℝ)
    (hb : ∀ t, Measurable (b t))
    (hGaussian : ∀ s t (hst : s ≤ t) (p : F.Slice t),
      (F.kernel s t hst p).map (b s) =
        gaussianReal (b t p) (2 * Real.toNNReal ((t : ℝ) - s)))
    (k a : ℝ) : F.HeatFlow where
  value t x := Real.exp (-k^2*(t : ℝ)) * Real.cos (k*(b t x-a))
  integrable s t hst p := by
    apply Integrable.of_bound
      ((measurable_const.mul ((Real.measurable_cos).comp
        (measurable_const.mul ((hb s).sub measurable_const)))).aestronglyMeasurable)
      (Real.exp (-k^2*(s : ℝ)))
    filter_upwards [] with y
    change ‖Real.exp (-k^2*(s : ℝ)) * Real.cos (k*(b s y-a))‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)
  reproduction s t hst p := by
    rw [integral_const_mul]
    rw [← integral_map (f := fun z : ℝ => Real.cos (k*(z-a)))
      (hb s).aemeasurable (by fun_prop),hGaussian]
    rw [integral_cos_sub_gaussianReal]
    have hst' : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr hst
    rw [NNReal.coe_mul,NNReal.coe_ofNat,Real.coe_toNNReal _ hst']
    rw [← mul_assoc, ← Real.exp_add]
    congr 1
    congr 1
    ring

/-- On a time interval bounded below, these actual heat flows are uniformly
bounded on all spatial slices. -/
theorem gaussianLineCosHeatFlow_bounded (b : ∀ t, F.Slice t → ℝ)
    (hb : ∀ t, Measurable (b t))
    (hGaussian : ∀ s t (hst : s ≤ t) (p : F.Slice t),
      (F.kernel s t hst p).map (b s) =
        gaussianReal (b t p) (2 * Real.toNNReal ((t : ℝ) - s)))
    (k a l : ℝ) (hl : ∀ t : I, l ≤ (t : ℝ)) :
    ∀ t x, |(gaussianLineCosHeatFlow F b hb hGaussian k a).value t x| ≤
      Real.exp (-k^2*l) := by
  intro t x
  change |Real.exp (-k^2*(t : ℝ)) * Real.cos (k*(b t x-a))| ≤ _
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  apply (mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)).trans
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (hl t) (neg_nonpos.mpr (sq_nonneg k))
end RicciFlow.VolumeDichotomy
