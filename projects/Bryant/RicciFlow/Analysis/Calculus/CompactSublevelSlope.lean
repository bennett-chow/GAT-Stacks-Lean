/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.Monotone
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! # Asymptotic slope from local descent on compact sublevels

The comparison uses minima of `f - λw` on the compact sublevels of `w`.
Only derivatives at the initial point of one curve through each point on the
tail enter. In particular the argument applies to functions on a quotient
that admit smooth local lifts.
-/

open Set Filter
open scoped Topology
namespace DifferentialGeometry.Analysis

private theorem eventually_lt_start {u : ℝ → ℝ} {a : ℝ} (hd : HasDerivAt u a 0) (ha : a < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), u t < u 0 := by
  filter_upwards [hd.tendsto_slope_zero_right.eventually_lt_const ha,
    self_mem_nhdsWithin] with t h ht
  have ht' : 0 < t := ht
  simp only [zero_add, smul_eq_mul] at h
  exact sub_neg.mp (Left.neg_of_mul_neg_right h (inv_pos.mpr ht').le)

private theorem bounded_below_of_sublevel_descent {X : Type*} [TopologicalSpace X] [T2Space X]
    {w v : X → ℝ} (hw : Continuous w) (hv : Continuous v)
    (hex : Tendsto w (cocompact X) atTop)
    (hd : ∀ᶠ x in cocompact X, ∃ y, w y ≤ w x ∧ v y < v x) :
    ∃ B : ℝ, ∀ x, B ≤ v x := by
  obtain ⟨K,hK,hD⟩ := mem_cocompact.mp hd
  obtain ⟨B,hB⟩ := hK.bddBelow_image hv.continuousOn
  refine ⟨B, fun x => ?_⟩
  obtain ⟨L,hL,hout⟩ := mem_cocompact.mp (hex.eventually_gt_atTop (w x))
  let S : Set X := {y | w y ≤ w x}
  have hS : IsCompact S := hL.of_isClosed_subset (isClosed_le hw continuous_const) (by
    intro y hy
    by_contra h
    exact (show w x < w y from hout h).not_ge (show w y ≤ w x from hy))
  have hne : S.Nonempty := ⟨x,show w x ≤ w x from le_rfl⟩
  obtain ⟨z,hz,hm⟩ := hS.exists_isMinOn hne hv.continuousOn
  have hk : z ∈ K := by
    by_contra h
    obtain ⟨y,hy,hy'⟩ := hD h
    exact hy'.not_ge (hm (show y ∈ S from hy.trans (show w z ≤ w x from hz)))
  exact (hB (mem_image_of_mem v hk)).trans (hm (show w x ≤ w x from le_rfl))

private theorem eventually_lt_quotient {X : Type*} [TopologicalSpace X] [T2Space X]
    {w f u v : X → ℝ} (hw : Continuous w) (hf : Continuous f)
    (hex : Tendsto w (cocompact X) atTop) {a b : ℝ} (ha : 0 < a)
    (hu : Tendsto u (cocompact X) (𝓝 a)) (hv : Tendsto v (cocompact X) (𝓝 b))
    (hcurve : ∀ᶠ x in cocompact X, ∃ γ : ℝ → X, γ 0 = x ∧
      HasDerivAt (fun t => w (γ t)) (-(u x)) 0 ∧ HasDerivAt (fun t => f (γ t)) (-(v x)) 0)
    {c : ℝ} (hc : c < b / a) :
    ∀ᶠ x in cocompact X, c < f x / w x := by
  obtain ⟨k, h₁, h₂⟩ := exists_between hc
  have hneg : k*a - b < 0 := sub_neg.mpr ((lt_div_iff₀ ha).mp h₂)
  have hl := ((tendsto_const_nhds (x := k)).mul hu).sub hv
  have hs := hf.sub ((continuous_const (y := k)).mul hw)
  obtain ⟨B,hB⟩ := bounded_below_of_sublevel_descent hw hs hex
    (by
      filter_upwards [hcurve, hu.eventually_const_lt ha, hl.eventually_lt_const hneg]
        with x hx hu' hv'
      obtain ⟨γ,hγ,dw,df⟩ := hx
      have d := df.sub (dw.const_mul k)
      have hn : -(v x) - k * -(u x) < 0 := by linarith only [hv']
      obtain ⟨t,ht,ht'⟩ := ((eventually_lt_start dw (neg_neg_of_pos hu')).and
        (eventually_lt_start d hn)).exists
      exact ⟨γ t, by simpa only [hγ] using ht.le,
        by simpa only [Pi.sub_apply,Pi.mul_apply,hγ] using ht'⟩)
  have hsmall : Tendsto (fun x => k + B / w x) (cocompact X) (𝓝 (k+0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hex)
  rw [add_zero] at hsmall
  filter_upwards [hsmall.eventually_const_lt h₁, hex.eventually_gt_atTop 0] with x hx hwx
  apply hx.trans_le
  apply (le_div_iff₀ hwx).mpr
  rw [add_mul, div_mul_cancel₀ _ hwx.ne']
  have hb : B ≤ f x - k * w x := hB x
  linarith only [hb]

/-- The ratio of the two functions converges to the ratio of their inward speeds
if the first function exhausts the space and has strictly positive limiting speed. -/
theorem tendsto_ratio_of_inward_derivatives {X : Type*} [TopologicalSpace X] [T2Space X]
    {w f u v : X → ℝ} (hw : Continuous w) (hf : Continuous f)
    (hex : Tendsto w (cocompact X) atTop) {a b : ℝ} (ha : 0 < a)
    (hu : Tendsto u (cocompact X) (𝓝 a)) (hv : Tendsto v (cocompact X) (𝓝 b))
    (hcurve : ∀ᶠ x in cocompact X, ∃ γ : ℝ → X, γ 0 = x ∧
      HasDerivAt (fun t => w (γ t)) (-(u x)) 0 ∧ HasDerivAt (fun t => f (γ t)) (-(v x)) 0) :
    Tendsto (fun x => f x / w x) (cocompact X) (𝓝 (b / a)) := by
  apply tendsto_order.mpr
  refine ⟨fun _ hc => eventually_lt_quotient hw hf hex ha hu hv hcurve hc, fun c hc => ?_⟩
  have hcurve' : ∀ᶠ x in cocompact X, ∃ γ : ℝ → X, γ 0 = x ∧
      HasDerivAt (fun t => w (γ t)) (-(u x)) 0 ∧
      HasDerivAt (fun t => -f (γ t)) (-(-v x)) 0 := by
    filter_upwards [hcurve] with x hx
    obtain ⟨γ,hγ,h₁,h₂⟩ := hx
    exact ⟨γ,hγ,h₁,h₂.neg⟩
  have ht := eventually_lt_quotient hw hf.neg hex ha hu hv.neg hcurve'
    (show -c < -b / a by simpa only [neg_div, neg_lt_neg_iff] using hc)
  simpa only [Pi.neg_apply,neg_div,neg_lt_neg_iff] using ht

end DifferentialGeometry.Analysis
