/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.TipSlope
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Inverting the squared-distance potential through the tip

The signed-distance potential `f(r)=V(r²)` has a critical point at the tip, while
`V′(0)=1/8`. The squared-distance function of potential admits a globally smooth real
extension from the physical closed half-line.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace BryantBlueprint

/-- A smooth function with strictly positive derivative on the closed physical half-line
and unbounded image there has a smooth real inverse extension on its physical image. -/
theorem exists_smooth_inverse_on_nonnegative {V : ℝ → ℝ} (hV : ContDiff ℝ ∞ V)
    (h0 : V 0 = 0) (hpos : ∀ s ≥ 0, 0 < deriv V s) (htop : Tendsto V atTop atTop) :
    ∃ J : ℝ → ℝ, ContDiff ℝ ∞ J ∧ ∀ s ≥ 0, J (V s) = s := by
  have hn : {s : ℝ | 0 < deriv V s} ∈ 𝓝 0 :=
    ((hV.deriv' (n := ∞)).continuous.continuousAt (x := 0)).eventually
      (Ioi_mem_nhds (hpos _ le_rfl))
  obtain ⟨d, hd, hdsub⟩ := Metric.mem_nhds_iff.mp hn
  let a := -d / 2
  have ha : a < 0 := by dsimp [a]; linarith
  have hdpos {s : ℝ} (hs : a < s) : 0 < deriv V s := by
    by_cases hs0 : 0 ≤ s
    · exact hpos _ hs0
    · apply hdsub
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      dsimp [a] at hs
      exact ⟨by linarith, by linarith⟩
  have hm : StrictMonoOn V (Ici a) := strictMonoOn_of_deriv_pos (convex_Ici _)
    hV.continuous.continuousOn
    (fun x hx => hdpos (by simpa using hx))
  have hneg : V a < 0 := by simpa only [h0] using hm (show a ≤ a from le_rfl) ha.le ha
  have him := hV.continuous.continuousOn.image_Ioi_of_strictMonoOn hm htop
  let I := Function.invFunOn V (Ioi a)
  have hinj := (hm.mono Ioi_subset_Ici_self).injOn
  have hI : ContDiffOn ℝ ∞ I (Ioi (V a)) := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ : z ∈ V '' Ioi a := by rw [him]; exact hz
    have hd' := (hV.differentiable (by simp) u).hasDerivAt.hasFDerivAt_equiv (hdpos hu).ne'
    have hc := hV.contDiffAt (x := u)
    have hleft : ∀ᶠ x in 𝓝 u, I (V x) = x := by
      filter_upwards [Ioi_mem_nhds (show a < u from hu)] with x hx using hinj.leftInvOn_invFunOn hx
    exact ((hc.to_localInverse hd' (by simp)).congr_of_eventuallyEq
      ((hc.hasStrictFDerivAt' hd' (by simp)).localInverse_unique hleft)).contDiffWithinAt
  let χ := fun s => Real.smoothTransition ((s - V a) / (-V a))
  let σ := fun s => s * χ s
  have hσ : ContDiff ℝ ∞ σ := contDiff_id.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hσpos (s : ℝ) : V a < σ s := by
    by_cases hl : s ≤ V a
    · have hχ : χ s = 0 := Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) (neg_nonneg.mpr hneg.le))
      simpa [σ, hχ] using hneg
    · have hh := lt_of_not_ge hl
      rcases le_total 0 s with hs | hs
      · exact hneg.trans_le (mul_nonneg hs (Real.smoothTransition.nonneg _))
      · apply hh.trans_le
        exact le_mul_of_le_one_right hs (Real.smoothTransition.le_one _)
  have heq {s : ℝ} (hs : 0 ≤ s) : σ s = s := by
    have hχ : χ s = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div (neg_pos.mpr hneg)).mpr (by linarith))
    simp [σ, hχ]
  refine ⟨I ∘ σ, contDiff_iff_contDiffAt.mpr (fun s =>
    (hI.contDiffAt (Ioi_mem_nhds (hσpos s))).comp s hσ.contDiffAt), fun s hs => ?_⟩
  have hVs : 0 ≤ V s := h0 ▸ hm.monotoneOn (show a ≤ 0 from ha.le) (ha.le.trans hs) hs
  rw [Function.comp_apply, heq hVs]
  exact hinj.leftInvOn_invFunOn (ha.trans_le hs)

namespace RadialModel
variable {b f V : ℝ → ℝ} (h : RadialModel b f)
  (hV : ContDiff ℝ ∞ V) (hform : ∀ r, f r = V (r ^ 2))

include hV hform

/-- First derivative when expressed in terms of squared geodesic distance. -/
theorem radial_slope_squared (r : ℝ) : deriv f r = 2 * r * deriv V (r ^ 2) := by
  have hd := (hV.differentiable (by simp) (r ^ 2)).hasDerivAt.comp (h := fun t : ℝ => t ^ 2) r
    ((hasDerivAt_id r).pow 2)
  have he : f =ᶠ[𝓝 r] V ∘ (fun t : ℝ => t ^ 2) := Eventually.of_forall hform
  rw [(hd.congr_of_eventuallyEq he).deriv]
  dsimp
  ring

include h

/-- Positivity and the value of the squared-distance potential derivative at the tip. -/
theorem squared_potential_slope_tip : deriv V 0 = 1 / 8 := by
  have hv := (hV.deriv' (n := ∞)).differentiable (by simp) (0 : ℝ) |>.hasDerivAt
  have hdv : HasDerivAt (fun r : ℝ => deriv V (r ^ 2)) 0 0 := by
    refine ((show HasDerivAt (deriv V) (deriv (deriv V) (0 ^ 2)) (0 ^ 2) by simpa using hv).comp
      (h := fun t : ℝ => t ^ 2) 0 ((hasDerivAt_id 0).pow 2)).congr_deriv ?_
    simp
  have hh := (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul hdv).congr_of_eventuallyEq
    (Eventually.of_forall (radial_slope_squared hV hform))
  have he := hh.deriv
  rw [h.potential_second_tip] at he
  dsimp at he
  linarith

/-- A globally smooth real extension of squared geodesic distance as a function of potential. -/
theorem exists_smooth_squared_inverse :
    ∃ J : ℝ → ℝ, ContDiff ℝ ∞ J ∧ ∀ r : ℝ, J (f r) = r ^ 2 := by
  have hdz {s : ℝ} (hs : 0 ≤ s) : 0 < deriv V s := by
    rcases hs.eq_or_lt with rfl | hp
    · rw [h.squared_potential_slope_tip hV hform]; norm_num
    · have hh := radial_slope_squared hV hform (√s)
      rw [Real.sq_sqrt hp.le] at hh
      by_contra! hn
      have hh' := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        (Real.sqrt_nonneg s)) hn
      exact (h.potential_slope_pos (Real.sqrt_pos.mpr hp)).not_ge (hh ▸ hh')
  have ht : Tendsto V atTop atTop := by
    apply (h.potential_atTop.comp Real.tendsto_sqrt_atTop).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    simp [Function.comp_apply, hform, Real.sq_sqrt hs]
  obtain ⟨J, hJ, hj⟩ := exists_smooth_inverse_on_nonnegative hV
    (by simpa [hform] using h.potential_tip) (fun _ hs => hdz hs) ht
  exact ⟨J, hJ, fun r => hform r ▸ hj _ (sq_nonneg r)⟩

end RadialModel
end BryantBlueprint
