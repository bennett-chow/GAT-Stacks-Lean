/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box216Claim229aPrime

/-! # Continuity of `x ↦ 𝒩_x(τ)` on a slice of the limit, over the limit comparison

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the limit argument of l.7598, with
Bamler I, arXiv:2008.07093, Theorem 5.9 (variation of the pointed Nash entropy in the base
point, in its common-slice comparison form).

* `Box216NashLimitComparisonStatement` (**child**): the comparison of Bamler I, Thm 5.9 on the
  limit, at a time `r ∈ (t - τ, t)`, with the transport distance of the kernels at `r`.
* `box216NashSliceContinuity_of_comparison` (**proved over the child**):
  `Box216NashSliceContinuityStatement`. The log term vanishes as `r ↗ t` and the kernels are
  `W₁`-`1`-Lipschitz (`wassersteinOne_kernel_le_edist`), so the comparison gives continuity.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology Metric
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-- **Child: the Nash comparison of Bamler I, Thm 5.9, on the limit, at an earlier time.**
Source: Bamler I (arXiv:2008.07093), Thm 5.9 (with the common-slice comparison proved here for
smooth closed flows as `pointedNashEntropy_comparison_all_dimensions_on`), passed to the limit
by Bamler III, Thm 2.10 (box #3, `Box210IntrinsicConvergenceStatement` with
`Box210RowNashStatement` and `Box210NullEveryStatement`). *Content:* for limit times
`t - τ < r < t`, there is `c ≥ 0` with
`𝒩_{x₁}(τ) - 𝒩_{x₂}(τ) ≤ c d_{W_1}^{𝒳_r}(ν_{x₁;r}, ν_{x₂;r}) + (n/2) log(τ / (r - (t - τ)))`
for all `x₁, x₂ ∈ 𝒳_t`. *Why true:* take row points `x_{j,i} → x_j` within `𝔉` at the common
time `t` (eventually; `Setting.exists_pointConvergesWithin_extend`). On the rows, with
`s = t - τ`, the maximum principle gives `R(·, s) ≥ -n / (2 (s + T_i))`, uniformly in `i` as
`T_i → T_∞ > -s`, so the smooth comparison holds with a uniform `c_{r'}` at every
`r' ∈ [(s + r)/2, r]`. For a.e. such `r'`, `r'` avoids the exceptional sets of the kernel
convergence for infinitely many `i`, so along those `i` the row `W_1`-distances at `r'`
converge to the limit one (the embeddings are isometric), which is at most the one at `r`
(monotonicity of `W_1` along conjugate heat flows); the entropies converge by Theorem 2.10
(`ν_{x_j;s}(𝒮*) = 0` since `s < t`). Letting `r' ↗ r` gives the bound with
`c = sup c_{r'}`. The distances are finite (`W_1 ≤ d_t(x₁, x₂)`), so `toReal` loses nothing.
No hypothesis `Ric = 0` is used. -/
def Box216NashLimitComparisonStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (t r : L.limit.times) (hrt : r < t) (τ : ℝ), (t : ℝ) - τ ∈ L.limit.times →
    (t : ℝ) - τ < r → ∃ c : ℝ, 0 ≤ c ∧ ∀ x₁ x₂ : L.flow.Slice t,
      L.nash t x₁ τ - L.nash t x₂ τ ≤
        c * (ProbabilityMeasure.wassersteinOne (L.flow.kernelProbability r t hrt.le x₁)
          (L.flow.kernelProbability r t hrt.le x₂)).toReal +
        (n : ℝ) / 2 * Real.log (τ / ((r : ℝ) - ((t : ℝ) - τ)))

/-- **`x ↦ 𝒩_x(τ)` is continuous on a slice of the limit** (`Box216NashSliceContinuityStatement`),
over the limit comparison. -/
theorem box216NashSliceContinuity_of_comparison (hcmp : Box216NashLimitComparisonStatement) :
    Box216NashSliceContinuityStatement := by
  intro n _ Y₀ τ₀ Tinf L _ t τ hτ hs
  rw [Metric.continuous_iff]
  intro b ε hε
  -- choose `r ∈ (t - τ, t)` with a small log term
  have hlog : Tendsto (fun r : ℝ => (n : ℝ) / 2 * Real.log (τ / (r - ((t : ℝ) - τ))))
      (𝓝[<] (t : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun r : ℝ => (n : ℝ) / 2 * Real.log (τ / (r - ((t : ℝ) - τ))))
        (t : ℝ) := by
      have : (t : ℝ) - ((t : ℝ) - τ) ≠ 0 := by rw [sub_sub_cancel]; exact hτ.ne'
      have h2 : τ / ((t : ℝ) - ((t : ℝ) - τ)) ≠ 0 := by
        rw [sub_sub_cancel, div_self hτ.ne']
        exact one_ne_zero
      fun_prop (disch := assumption)
    have h0 : (n : ℝ) / 2 * Real.log (τ / ((t : ℝ) - ((t : ℝ) - τ))) = 0 := by
      rw [sub_sub_cancel, div_self hτ.ne', Real.log_one, mul_zero]
    rw [← h0]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ r : ℝ in 𝓝[<] (t : ℝ), (t : ℝ) - τ < r ∧
      (n : ℝ) / 2 * Real.log (τ / (r - ((t : ℝ) - τ))) < ε / 2 := by
    have h1 : ∀ᶠ r : ℝ in 𝓝[<] (t : ℝ), (t : ℝ) - τ < r :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT (by linarith : (t : ℝ) - τ < t)) fun r hr => hr.1
    exact h1.and (hlog.eventually_lt_const (by linarith))
  obtain ⟨r, ⟨hsr, hrε⟩, hrt⟩ := (hev.and self_mem_nhdsWithin).exists
  have hr : r ∈ L.limit.times := L.ordConnected.out hs t.2 ⟨hsr.le, le_of_lt hrt⟩
  have hrt' : (⟨r, hr⟩ : L.limit.times) < t := hrt
  obtain ⟨c, hc0, hc⟩ := hcmp L t ⟨r, hr⟩ hrt' τ hs hsr
  have hW : ∀ x y : L.flow.Slice t, (ProbabilityMeasure.wassersteinOne
      (L.flow.kernelProbability ⟨r, hr⟩ t hrt'.le x)
      (L.flow.kernelProbability ⟨r, hr⟩ t hrt'.le y)).toReal ≤ dist x y := fun x y => by
    have h := wassersteinOne_kernel_le_edist L.flow ⟨r, hr⟩ t hrt'.le x y
    rw [edist_dist] at h
    exact ENNReal.toReal_le_of_le_ofReal dist_nonneg h
  refine ⟨ε / (2 * (c + 1)), by positivity, fun a hab => ?_⟩
  have hcδ : c * dist a b ≤ ε / 2 := by
    calc c * dist a b ≤ c * (ε / (2 * (c + 1))) := mul_le_mul_of_nonneg_left hab.le hc0
      _ ≤ ε / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  have h1 := hc a b
  have h2 := hc b a
  have hab' := hW a b
  have hba := hW b a
  rw [dist_comm b a] at hba
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hab' hc0]
  · nlinarith [mul_le_mul_of_nonneg_left hba hc0]

end RicciFlow.Bamler.Structure
