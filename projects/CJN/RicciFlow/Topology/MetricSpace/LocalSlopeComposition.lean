/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Topology.MetricSpace.PointwiseSlopeMultiplier
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Local outer composition and the C1 slope chain bound

A local Lipschitz bound for the outer scalar function suffices near the image
of a continuity point. If the outer function is C1 and the inner function is
Lipschitz, continuity of the derivative sharpens the coefficient to the actual
absolute derivative at the image point. Finite inner slope controls the limit.
-/

noncomputable section
open Set Filter
open scoped Topology ENNReal NNReal
namespace Metric
variable {X : Type*} [PseudoMetricSpace X]

theorem asymptoticLipschitz_comp_le_of_local
    {ψ : ℝ → ℝ} {f : X → ℝ} {x : X} (hf : ContinuousAt f x)
    {r : ℝ} (hr : 0 < r) {K : ℝ≥0} (hψ : LipschitzOnWith K ψ (ball (f x) r)) :
    asymptoticLipschitz (ψ ∘ f) x ≤ (K : ℝ≥0∞) * asymptoticLipschitz f x := by
  obtain ⟨s, hs, hfs⟩ := Metric.eventually_nhds_iff.mp
    (hf.eventually (ball_mem_nhds (f x) hr))
  by_cases hK : K = 0
  · subst K
    have hcomp : LipschitzOnWith 0 (ψ ∘ f) (ball x s) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro y hy z hz
      simpa only [Function.comp_apply, NNReal.coe_zero, zero_mul] using
        hψ.dist_le_mul (f y) (hfs hy) (f z) (hfs hz)
    simpa only [ENNReal.coe_zero, zero_mul] using
      asymptoticLipschitz_le_of_lipschitzOn hs hcomp
  · have hK' : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast hK
    conv_rhs => unfold asymptoticLipschitz
    simp_rw [ENNReal.mul_iInf_of_ne hK' ENNReal.coe_ne_top]
    refine le_iInf fun t => le_iInf fun ht => le_iInf fun L => le_iInf fun hL => ?_
    have hf' : LipschitzOnWith L f (ball x (min t s)) :=
      hL.mono (ball_subset_ball (min_le_left t s))
    have hmaps : MapsTo f (ball x (min t s)) (ball (f x) r) := by
      intro y hy
      exact hfs (hy.trans_le (min_le_right t s))
    have hh := asymptoticLipschitz_le_of_lipschitzOn (lt_min ht hs) (hψ.comp hf' hmaps)
    simpa only [ENNReal.coe_mul] using hh

/-- A C1 outer scalar function gives the pointwise derivative chain bound. -/
theorem asymptoticLipschitz_comp_le_deriv
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {f : X → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (x : X) :
    asymptoticLipschitz (ψ ∘ f) x ≤
      (‖deriv ψ (f x)‖₊ : ℝ≥0∞) * asymptoticLipschitz f x := by
  have hb (ε : ℝ) (hε : 0 < ε) : asymptoticLipschitz (ψ ∘ f) x ≤
      ENNReal.ofReal (‖deriv ψ (f x)‖ + ε) * asymptoticLipschitz f x := by
    have hevent : ∀ᶠ y in 𝓝 (f x), ‖deriv ψ y‖ < ‖deriv ψ (f x)‖ + ε :=
      (hψ.continuous_deriv_one.norm.continuousAt).eventually
        (gt_mem_nhds (lt_add_of_pos_right _ hε))
    obtain ⟨r, hr, hbound⟩ := Metric.eventually_nhds_iff.mp hevent
    let C : ℝ≥0 := ‖deriv ψ (f x)‖₊ + ⟨ε, hε.le⟩
    have hC : LipschitzOnWith C ψ (ball (f x) r) :=
      (convex_ball (f x) r).lipschitzOnWith_of_nnnorm_deriv_le
        (fun y _ => (hψ.differentiable (by norm_num)).differentiableAt)
        (fun y hy => by exact_mod_cast (hbound hy).le)
    have h := asymptoticLipschitz_comp_le_of_local hf.continuous.continuousAt hr hC
    have he : ENNReal.ofReal (‖deriv ψ (f x)‖ + ε) = (C : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal (p := C)]
      rfl
    rwa [he]
  have hc : Tendsto (fun n : ℕ => ENNReal.ofReal
      (‖deriv ψ (f x)‖ + 1 / (n + 1 : ℝ))) atTop
      (𝓝 (‖deriv ψ (f x)‖₊ : ℝ≥0∞)) := by
    have h0 : Tendsto (fun n : ℕ => ‖deriv ψ (f x)‖ + 1 / (n + 1 : ℝ))
        atTop (𝓝 ‖deriv ψ (f x)‖) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := ‖deriv ψ (f x)‖)).add
        tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [Function.comp_def, ofReal_norm, enorm_eq_nnnorm] using
      (ENNReal.continuous_ofReal.tendsto _).comp h0
  exact ge_of_tendsto (ENNReal.Tendsto.mul_const hc
    (Or.inr (asymptoticLipschitz_ne_top hf x)))
    (Eventually.of_forall fun n => hb (1 / (n + 1 : ℝ)) (by positivity))

end Metric
