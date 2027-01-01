/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Four.Tip.Profiles
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Four.DistanceTip
import RicciFlow.Analysis.Calculus.Deriv.OneSidedSign

/-! # The physical Bryant tip enters the positive-curvature region

The signs follow from the regular squared-distance derivatives at the tip.
In geodesic distance the warping function has zero second derivative at zero,
so strict concavity is asserted at positive distance. -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian

namespace BryantFour

/-- A smooth four-dimensional tip, in signed distance, with both physical
soliton equations and strict sign information on an entire positive interval. -/
theorem exists_distance_tip :
    ∃ (A B : ℝ → ℝ) (d e : ℝ), 0 < d ∧ 0 < e ∧
      ContDiffOn ℝ ∞ A (Ioo (-d) d) ∧ ContDiffOn ℝ ∞ B (Ioo (-d) d) ∧ A 0 = 1 ∧
      ContDiffOn ℝ ∞ (radialProfileWarping A) (Ioo (-e) e) ∧
      ContDiffOn ℝ ∞ (tipPotential B) (Ioo (-e) e) ∧
      ∀ r ∈ Ioo 0 e,
        let b := radialProfileWarping A
        let F := tipPotential B
        0 < b r ∧ 0 < deriv b r ∧ deriv b r < 1 ∧ deriv (deriv b) r < 0 ∧
        deriv F r < 0 ∧
        deriv (deriv F) r = 3 * deriv (deriv b) r / b r ∧
        deriv F r * b r * deriv b r = b r * deriv (deriv b) r - 2 * (1 - (deriv b r)^2) := by
  obtain ⟨d, hd, A, B, hA, hB, hA0, _, hAk, hBk, hhalf, hEq⟩ :=
    exists_tip_profiles (-1) 0
  let C := radialProfileSlope A
  have hn : Ioo (-d) d ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hd) hd
  have hC : ContDiffOn ℝ ∞ C (Ioo (-d) d) :=
    hA.add ((contDiffOn_const.mul contDiffOn_id).mul (hA.deriv_of_isOpen isOpen_Ioo (by simp)))
  have hC0 : C 0 = 1 := by simp [C, radialProfileSlope, hA0]
  have hCd : HasDerivAt C (-3) 0 := by
    simpa [C, hAk.deriv] using
      hasDerivAt_radialProfileSlope_zero ((hA.contDiffAt hn).of_le (by simp))
  have hCpos := hCd.continuousAt.eventually_const_lt (show 0 < C 0 by rw [hC0]; norm_num)
  have hCneg := ((hC.deriv_of_isOpen (m := ∞) isOpen_Ioo (by simp)).contDiffAt hn).continuousAt
    |>.eventually_lt_const (show deriv C 0 < 0 by rw [hCd.deriv]; norm_num)
  have hBneg := ((hB.deriv_of_isOpen (m := ∞) isOpen_Ioo (by simp)).contDiffAt hn).continuousAt
    |>.eventually_lt_const (show deriv B 0 < 0 by rw [hBk.deriv]; norm_num)
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      s < d ∧ 0 < C s ∧ C s < 1 ∧ deriv C s < 0 ∧ deriv B s < 0 := by
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hd),
      hCpos.filter_mono nhdsWithin_le_nhds, hCd.eventually_lt_nhdsGT (by norm_num),
      hCneg.filter_mono nhdsWithin_le_nhds, hBneg.filter_mono nhdsWithin_le_nhds] with
      s hsd hp hlt hc hb
    exact ⟨hsd, hp, hC0 ▸ hlt, hc, hb⟩
  obtain ⟨δ, hδ, hsmallδ⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hsmall
  have hδd := (hsmallδ ⟨hδ, le_rfl⟩).1
  let e := Real.sqrt δ
  have he : 0 < e := Real.sqrt_pos.mpr hδ
  have he2 : e ^ 2 = δ := Real.sq_sqrt hδ.le
  have hsq (r : ℝ) (hr : r ∈ Ioo (-e) e) : r ^ 2 < δ := by
    rw [← he2]
    nlinarith [mul_pos (show 0 < r + e by linarith [hr.1])
      (show 0 < e - r by linarith [hr.2])]
  have hm : MapsTo (fun r : ℝ => r^2) (Ioo (-e) e) (Ioo (-d) d) := fun r hr =>
    ⟨lt_of_lt_of_le (neg_lt_zero.mpr hd) (sq_nonneg _), (hsq r hr).trans hδd⟩
  have hsm : ContDiffOn ℝ ∞ (fun r : ℝ => r^2) (Ioo (-e) e) := by fun_prop
  refine ⟨A, B, d, e, hd, he, hA, hB, hA0, contDiffOn_id.mul (hA.comp hsm hm),
    hB.comp hsm hm, ?_⟩
  intro r hr
  have hr' : r ∈ Ioo (-e) e := ⟨(neg_lt_zero.mpr he).trans hr.1, hr.2⟩
  have hs := hm hr'
  obtain ⟨_, hp, hlt, hc, hb⟩ := hsmallδ ⟨sq_pos_of_pos hr.1, (hsq r hr').le⟩
  have ha : 0 < A (r^2) := lt_of_lt_of_le (by norm_num) (hhalf _ ⟨hs.1.le, hs.2.le⟩)
  have hbd := (tipWarp_deriv ((hA.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt
    (by simp))).deriv
  have hfd := (tipPotential_deriv ((hB.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt
    (by simp))).deriv
  refine ⟨mul_pos hr.1 ha, hbd ▸ hp, hbd ▸ hlt, ?_, ?_,
    distance_equations isOpen_Ioo hA hB hr.1 hs ha (hEq _ hs)⟩
  · rw [tipWarp_second isOpen_Ioo hA hs]
    exact mul_neg_of_pos_of_neg (by linarith [hr.1]) hc
  · rw [hfd]
    exact mul_neg_of_pos_of_neg (by linarith [hr.1]) hb

end BryantFour
