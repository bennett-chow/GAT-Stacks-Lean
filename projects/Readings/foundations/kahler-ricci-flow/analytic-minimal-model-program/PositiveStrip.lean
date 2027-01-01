/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Distribution.TentIntegration
import DifferentialGeometry.Analysis.Integration.Convolution.Derivatives
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Positive distributions on an open parameter interval

Only smooth nonnegative tests are used on the distribution. We mollify the
coefficient functions first. The limit requires convergence of their values,
never convergence of derivatives.
-/

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Convolution

namespace Real

/-- Positivity of the distribution A + s M' + s² H'' on the open strip. -/
def PositiveStrip (R s : ℝ) (A M H : ℝ → ℝ) : Prop :=
  ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo (-R) R →
    (∀ x, 0 ≤ ψ x) →
    0 ≤ (∫ r, ψ r * A r) - s * (∫ r, deriv ψ r * M r) +
      s ^ 2 * ∫ r, deriv (deriv ψ) r * H r

private noncomputable def sm (k f : ℝ → ℝ) : ℝ → ℝ :=
  k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

private theorem sm_apply (k f : ℝ → ℝ) (x : ℝ) :
    sm k f x = ∫ r, k (x - r) * f r := by
  unfold sm
  rw [convolution_eq_swap]
  rfl

private theorem sm_deriv {k f : ℝ → ℝ} (hc : HasCompactSupport k) (hk : ContDiff ℝ ∞ k)
    (hf : Continuous f) : deriv (sm k f) = sm (deriv k) f := by
  funext x
  rw [← fderiv_apply_one_eq_deriv]
  exact fderiv_convolution_left_apply _ hc (hk.of_le (by simp))
    hf.locallyIntegrable x 1

variable {R s d : ℝ} {A M H : ℝ → ℝ}

/-- A bump centered at x tests the smooth inequality as long as its support
fits in the open interval. The minus signs cancel only in the mixed term. -/
theorem PositiveStrip.bump (h : PositiveStrip R s A M H)
    (hM : Continuous M) (hH : Continuous H) (k : ContDiffBump (0 : ℝ))
    (hfit : k.rOut < R - d) {x : ℝ} (hx : x ∈ Icc (-d) d) :
    let F := fun f : ℝ → ℝ => k.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
    0 ≤ F A x + s * deriv (F M) x + s ^ 2 * deriv (deriv (F H)) x := by
  let K := k.normed (volume : Measure ℝ)
  let ψ := fun r => K (x - r)
  have hk : ContDiff ℝ ∞ K := k.contDiff_normed
  have hc : HasCompactSupport K := k.hasCompactSupport_normed
  have fit : tsupport ψ ⊆ Ioo (-R) R := by
    intro r hr
    have u : x - r ∈ tsupport K :=
      tsupport_comp_subset_preimage K (continuous_const.sub continuous_id) hr
    unfold K at u
    rw [k.tsupport_normed_eq, mem_closedBall, dist_zero_right, Real.norm_eq_abs,
      abs_le] at u
    constructor <;> linarith [hx.1, hx.2]
  have test := h ψ (hk.comp (contDiff_const.sub contDiff_id))
    (hc.comp_homeomorph (Homeomorph.subLeft x)) fit (fun r => k.nonneg_normed _)
  have one : deriv ψ = fun r => -deriv K (x - r) := by
    funext r
    exact deriv_comp_const_sub K x r
  have two : deriv (deriv ψ) = fun r => deriv (deriv K) (x - r) := by
    rw [one]
    funext r
    change deriv (-(fun y => deriv K (x - y))) r = _
    simp only [deriv.neg, deriv_comp_const_sub, neg_neg]
  rw [two, one] at test
  simp only [neg_mul, integral_neg, mul_neg, sub_neg_eq_add] at test
  change 0 ≤ sm K A x + s * deriv (sm K M) x + s ^ 2 * deriv (deriv (sm K H)) x
  rw [sm_deriv hc hk hM, sm_deriv hc hk hH,
    sm_deriv hc.deriv (hk.deriv' (n := ∞)) hH, sm_apply, sm_apply, sm_apply]
  exact test

private theorem integral_joint_limit {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hc : ∀ i, Continuous (F i)) (hf : Continuous f)
    (lim : ∀ x, Tendsto (fun p : ℕ × ℝ => F p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x))) (d : ℝ) :
    Tendsto (fun i => ∫ r in (0 : ℝ)..d, F i r) atTop (𝓝 (∫ r in (0 : ℝ)..d, f r)) := by
  have h : TendstoLocallyUniformly F f atTop := by
    rw [tendstoLocallyUniformly_iff_forall_tendsto]
    intro x
    exact (((hf.tendsto x).comp tendsto_snd).prodMk_nhds (lim x)).mono_right
      (nhds_le_uniformity _)
  exact TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
    (Eventually.of_forall fun i => (hc i).continuousOn)
    (tendstoLocallyUniformly_iff_forall_isCompact.mp h _ isCompact_uIcc)

private theorem sm_cont {k f : ℝ → ℝ} (hc : HasCompactSupport k) (hk : ContDiff ℝ ∞ k)
    (hf : Continuous f) : ContDiff ℝ ∞ (sm k f) :=
  hc.contDiff_convolution_left _ hk hf.locallyIntegrable

/-- Test a distribution of order two by a tent at fixed positive width
strictly inside the strip. All three entries on the right use values only. -/
theorem PositiveStrip.tent (h : PositiveStrip R s A M H) (hA : Continuous A)
    (hM : Continuous M) (hH : Continuous H) (hd : 0 < d) (inside : d < R) :
    0 ≤ tentValue A d + s * tentSlope M d + 4 * s ^ 2 * tentDiagonal H d := by
  let k (i : ℕ) : ContDiffBump (0 : ℝ) :=
    ⟨(1 / ((i : ℝ) + 1)) / 2, 1 / ((i : ℝ) + 1), by positivity,
      half_lt_self (by positivity)⟩
  let F (i : ℕ) := sm ((k i).normed (volume : Measure ℝ))
  have shrink : Tendsto (fun i => (k i).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have reg (i : ℕ) {f : ℝ → ℝ} (hf : Continuous f) : ContDiff ℝ ∞ (F i f) :=
    sm_cont (k i).hasCompactSupport_normed (k i).contDiff_normed hf
  have lim {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
      Tendsto (fun p : ℕ × ℝ => F p.1 f p.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x)) := by
    exact ContDiffBump.convolution_tendsto_right (φ := fun p : ℕ × ℝ => k p.1)
      (g := fun _ => f) (μ := volume) (shrink.comp tendsto_fst)
      (Eventually.of_forall fun _ => hf.aestronglyMeasurable)
      ((hf.tendsto x).comp tendsto_snd) tendsto_snd
  have neg (x : ℝ) : Tendsto (fun p : ℕ × ℝ => (p.1, -p.2))
      (atTop ×ˢ 𝓝 x) (atTop ×ˢ 𝓝 (-x)) :=
    tendsto_fst.prodMk ((continuous_neg.tendsto x).comp tendsto_snd)
  have val : Tendsto (fun i => tentValue (F i A) d) atTop (𝓝 (tentValue A d)) := by
    unfold tentValue
    apply Tendsto.div_const
    apply integral_joint_limit
    · intro i
      have := (reg i hA).continuous
      fun_prop
    · fun_prop
    · intro x
      exact (tendsto_snd.const_sub d).mul ((lim hA x).add ((lim hA (-x)).comp (neg x)))
  have slope : Tendsto (fun i => tentSlope (F i M) d) atTop (𝓝 (tentSlope M d)) := by
    unfold tentSlope
    apply Tendsto.div_const
    apply integral_joint_limit
    · intro i
      have := (reg i hM).continuous
      fun_prop
    · fun_prop
    · intro x
      exact (lim hM x).sub ((lim hM (-x)).comp (neg x))
  have point (x : ℝ) : Tendsto (fun i => F i H x) atTop (𝓝 (H x)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) shrink hH x
  have last : Tendsto (fun i => tentDiagonal (F i H) d) atTop (𝓝 (tentDiagonal H d)) :=
    (((point d).add (point (-d))).sub ((point 0).const_mul 2)).div_const _
  apply ge_of_tendsto ((val.add (slope.const_mul s)).add (last.const_mul (4 * s ^ 2)))
  filter_upwards [shrink.eventually (gt_mem_nhds (sub_pos.mpr inside))] with i hi
  have h₁ : ContDiff ℝ ∞ (deriv (F i M)) := (reg i hM).deriv'
  have h₂ : ContDiff ℝ ∞ (deriv (F i H)) := (reg i hH).deriv'
  exact tent_nonneg_of_smooth hd (reg i hA).continuous ((reg i hM).differentiable (by simp))
    h₁.continuous ((reg i hH).differentiable (by simp)) (h₂.differentiable (by simp))
    (h₂.deriv' (n := ∞)).continuous (fun _ hx => h.bump hM hH (k i) hi hx)

end Real
