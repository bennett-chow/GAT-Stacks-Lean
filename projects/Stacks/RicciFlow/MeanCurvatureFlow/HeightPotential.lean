/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # A height potential for the deviation from the mean

Source: "Changing the normal label with small energy",
<https://ricciflow.org/threetheorems/mean-curvature-flow/singularities/angle.html>,
sections "A potential on the unit sphere", "A potential for the deviation from the mean" and
"Why can we prescribe the values at both poles?".

Let `W` be a continuous function of the height `z ∈ [-1, 1]` on the unit sphere, and let
`W̄ = ½ ∫_{-1}^1 W dz` be its mean. The page solves
`((1 - z²) ϕ')' = W̄ - W` with `ϕ(-1) = ϕ(1) = 0`. Integrate the right side from `-1` to `z`;
call the result `numer W z`. Then `ϕ' = numer W z / (1 - z²)`, and `ϕ` is normalised by
`ϕ(1) = 0`. This file proves:

* `numer W 1 = 0`, by the definition of `W̄`;
* `numer W` is odd when `W` is even;
* if `W = 0` on `[1 - δ, 1]`, then `ϕ' = -W̄/(1 + z)` on `[1 - δ, 1)`; if `W = 0` on
  `[-1, -1 + δ]`, then `ϕ' = W̄/(1 - z)` on `(-1, -1 + δ]`;
* the flux `(1 - z²) ϕ'` has derivative `W̄ - W` on `(-1, 1)`;
* `ϕ` has derivative `ϕ'` on `(-1, 1)`;
* `ϕ` is even, so `ϕ(-1) = ϕ(1) = 0`.

Lean treats `W` as an arbitrary continuous function. The page's choice
`W = (1 - z²)(F_K')²`, its formula for `W̄`, and the band formula identifying
`((1 - z²) ϕ')'` with the Laplacian of `ϕ(z)` on the sphere are the page's and are not
formalized here. Lean's convention `x / 0 = 0` makes `phiDeriv W (±1)` a junk value at a
single point; it does not affect the integrals.

The page's claims that `ϕ` is smooth and that `|ϕ'| + |ϕ''| ≤ C/K` on the end intervals are
not formalized; `ϕ''` is not stated. The values `ϕ(±1) = 0` are values of the defining
integral; continuity of `ϕ` at the poles is not stated.
-/

namespace RicciFlow.MeanCurvatureFlow.HeightPotential

open Set Filter Topology MeasureTheory intervalIntegral

/-- Half the integral of `W` over `[-1, 1]`: the mean `W̄` of `W` against `dz/2`. -/
noncomputable def wbar (W : ℝ → ℝ) : ℝ := (1 / 2) * ∫ z in (-1 : ℝ)..1, W z

/-- The numerator `∫_{-1}^z (W̄ - W(t)) dt`: the flux `(1 - z²) ϕ'(z)` of the potential. -/
noncomputable def numer (W : ℝ → ℝ) (z : ℝ) : ℝ := ∫ t in (-1 : ℝ)..z, (wbar W - W t)

/-- The derivative of the potential, `ϕ'(z) = numer W z / (1 - z²)`. -/
noncomputable def phiDeriv (W : ℝ → ℝ) (z : ℝ) : ℝ := numer W z / (1 - z ^ 2)

/-- The potential `ϕ(z) = -∫_z^1 ϕ'(t) dt`, normalised by `ϕ(1) = 0`. -/
noncomputable def phi (W : ℝ → ℝ) (z : ℝ) : ℝ := -∫ t in z..1, phiDeriv W t

/-- The numerator vanishes at the north pole: `∫_{-1}^1 (W̄ - W) = 2 W̄ - ∫_{-1}^1 W = 0`. -/
theorem numer_one :
    ∀ W : ℝ → ℝ, IntervalIntegrable W MeasureTheory.volume (-1) 1 →
      RicciFlow.MeanCurvatureFlow.HeightPotential.numer W 1 = 0 := by
  intro W hW
  rw [numer, integral_sub intervalIntegrable_const hW, intervalIntegral.integral_const, wbar]
  simp only [smul_eq_mul]
  ring

/-- The numerator has derivative `W̄ - W(z)` everywhere. -/
lemma numer_hasDerivAt {W : ℝ → ℝ} (hW : Continuous W) (z : ℝ) :
    HasDerivAt (numer W) (wbar W - W z) z :=
  ((continuous_const.sub hW).integral_hasStrictDerivAt (-1) z).hasDerivAt

/-- The numerator is continuous. -/
lemma numer_continuous {W : ℝ → ℝ} (hW : Continuous W) : Continuous (numer W) :=
  continuous_iff_continuousAt.2 fun z => (numer_hasDerivAt hW z).continuousAt

/-- For even `W`, the numerator is odd: `numer W (-z) = ∫_z^1 (W̄ - W) = -numer W z`. -/
theorem numer_neg :
    ∀ W : ℝ → ℝ, Continuous W → (∀ z, W (-z) = W z) → ∀ z,
      RicciFlow.MeanCurvatureFlow.HeightPotential.numer W (-z) =
        -RicciFlow.MeanCurvatureFlow.HeightPotential.numer W z := by
  intro W hW hev z
  have hf : Continuous fun t => wbar W - W t := continuous_const.sub hW
  have h1 : numer W (-z) = ∫ t in z..1, (wbar W - W t) := by
    have := integral_comp_neg (a := z) (b := 1) (fun t => wbar W - W t)
    simp only [hev] at this
    rw [numer, ← this]
  have h2 : numer W z + ∫ t in z..1, (wbar W - W t) = 0 := by
    rw [numer, integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]
    exact numer_one W (hW.intervalIntegrable _ _)
  linarith

/-- Near the north pole, where `W = 0`, the derivative is `ϕ' = -W̄/(1 + z)`. -/
theorem phiDeriv_near_one :
    ∀ (W : ℝ → ℝ) (δ : ℝ), Continuous W → 0 < δ → (∀ z, 1 - δ ≤ z → z ≤ 1 → W z = 0) →
      ∀ z, 1 - δ ≤ z → z < 1 →
        RicciFlow.MeanCurvatureFlow.HeightPotential.phiDeriv W z =
          -RicciFlow.MeanCurvatureFlow.HeightPotential.wbar W / (1 + z) := by
  intro W δ hW _ h0 z hz hz1
  have hf : Continuous fun t => wbar W - W t := continuous_const.sub hW
  have htail : ∫ t in z..1, (wbar W - W t) = (1 - z) * wbar W := by
    rw [integral_congr (g := fun _ => wbar W), intervalIntegral.integral_const,
      smul_eq_mul]
    intro t ht
    rw [uIcc_of_le hz1.le] at ht
    simp [h0 t (hz.trans ht.1) ht.2]
  have hnum : numer W z = -((1 - z) * wbar W) := by
    have h2 : numer W z + ∫ t in z..1, (wbar W - W t) = 0 := by
      rw [numer, integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
        (hf.intervalIntegrable _ _)]
      exact numer_one W (hW.intervalIntegrable _ _)
    linarith
  have hne : (1 - z) ≠ 0 := by linarith
  rw [phiDeriv, hnum, show (1 - z ^ 2) = (1 - z) * (1 + z) by ring, neg_div, neg_div,
    mul_div_mul_left _ _ hne]

/-- Near the south pole, where `W = 0`, the derivative is `ϕ' = W̄/(1 - z)`. -/
theorem phiDeriv_near_neg_one :
    ∀ (W : ℝ → ℝ) (δ : ℝ), Continuous W → 0 < δ → (∀ z, -1 ≤ z → z ≤ -1 + δ → W z = 0) →
      ∀ z, -1 < z → z ≤ -1 + δ →
        RicciFlow.MeanCurvatureFlow.HeightPotential.phiDeriv W z =
          RicciFlow.MeanCurvatureFlow.HeightPotential.wbar W / (1 - z) := by
  intro W δ _ _ h0 z hz hzδ
  have hnum : numer W z = (1 + z) * wbar W := by
    rw [numer, integral_congr (g := fun _ => wbar W), intervalIntegral.integral_const,
      smul_eq_mul]
    · ring
    intro t ht
    rw [uIcc_of_le hz.le] at ht
    simp [h0 t ht.1 (ht.2.trans hzδ)]
  have hne : (1 + z) ≠ 0 := by linarith
  rw [phiDeriv, hnum, show (1 - z ^ 2) = (1 + z) * (1 - z) by ring,
    mul_div_mul_left _ _ hne]

/-- The flux `(1 - z²) ϕ'(z)` has derivative `W̄ - W(z)` on the open interval `(-1, 1)`. -/
theorem flux_hasDerivAt :
    ∀ W : ℝ → ℝ, Continuous W → ∀ z, -1 < z → z < 1 →
      HasDerivAt
        (fun u => (1 - u ^ 2) * RicciFlow.MeanCurvatureFlow.HeightPotential.phiDeriv W u)
        (RicciFlow.MeanCurvatureFlow.HeightPotential.wbar W - W z) z := by
  intro W hW z hz1 hz2
  refine (numer_hasDerivAt hW z).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hz1 hz2] with u hu
  have hne : (1 - u ^ 2) ≠ 0 := by nlinarith [hu.1, hu.2]
  rw [phiDeriv, mul_div_cancel₀ _ hne]

/-- `ϕ'` is continuous on `(-1, 1)`, where `1 - z² ≠ 0`. -/
lemma phiDeriv_continuousOn {W : ℝ → ℝ} (hW : Continuous W) :
    ContinuousOn (phiDeriv W) (Ioo (-1) 1) := by
  intro u hu
  have hne : (1 - u ^ 2) ≠ 0 := by nlinarith [hu.1, hu.2]
  have h : ContinuousAt (fun u => numer W u / (1 - u ^ 2)) u :=
    (numer_continuous hW).continuousAt.div (by fun_prop) hne
  exact h.continuousWithinAt

/-- `ϕ'` is integrable on `[z, 1]` for `-1 < z`, when `W` vanishes near the north pole. -/
lemma phiDeriv_intervalIntegrable {W : ℝ → ℝ} {δ : ℝ} (hW : Continuous W) (hδ : 0 < δ)
    (h0 : ∀ z, 1 - δ ≤ z → z ≤ 1 → W z = 0) {z : ℝ} (hz1 : -1 < z) (hz2 : z < 1) :
    IntervalIntegrable (phiDeriv W) volume z 1 := by
  set c := max z (1 - δ) with hc
  have hzc : z ≤ c := le_max_left _ _
  have hc1 : c < 1 := max_lt hz2 (by linarith)
  refine IntervalIntegrable.trans (b := c) ?_ ?_
  · exact ((phiDeriv_continuousOn hW).mono
      (Icc_subset_Ioo hz1 hc1)).intervalIntegrable_of_Icc hzc
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hc1.le,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    have hcont : ContinuousOn (fun t : ℝ => -wbar W / (1 + t)) (Icc c 1) := by
      intro t ht
      have : (1 + t) ≠ 0 := by linarith [ht.1, hzc]
      exact (continuousAt_const.div (by fun_prop) this).continuousWithinAt
    refine (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
    intro t ht
    exact (phiDeriv_near_one W δ hW hδ h0 t ((le_max_right _ _).trans ht.1.le) ht.2).symm

/-- The potential has derivative `ϕ'` on `(-1, 1)`. -/
theorem phi_hasDerivAt :
    ∀ (W : ℝ → ℝ) (δ : ℝ), Continuous W → 0 < δ → (∀ z, 1 - δ ≤ z → z ≤ 1 → W z = 0) →
      ∀ z, -1 < z → z < 1 →
        HasDerivAt (RicciFlow.MeanCurvatureFlow.HeightPotential.phi W)
          (RicciFlow.MeanCurvatureFlow.HeightPotential.phiDeriv W z) z := by
  intro W δ hW hδ h0 z hz1 hz2
  have hmem : z ∈ Ioo (-1 : ℝ) 1 := ⟨hz1, hz2⟩
  have h := integral_hasDerivAt_left (phiDeriv_intervalIntegrable hW hδ h0 hz1 hz2)
    ((phiDeriv_continuousOn hW).stronglyMeasurableAtFilter isOpen_Ioo z hmem)
    ((phiDeriv_continuousOn hW).continuousAt (Ioo_mem_nhds hz1 hz2))
  convert h.neg using 1
  · ext u
    simp [phi]
  · simp

/-- The normalisation `ϕ(1) = 0`. -/
theorem phi_one :
    ∀ W : ℝ → ℝ, RicciFlow.MeanCurvatureFlow.HeightPotential.phi W 1 = 0 := by
  intro W
  simp [phi]

/-- The potential is even: `ϕ'` is odd and integrates to zero over `[-1, 1]`. -/
theorem phi_neg :
    ∀ (W : ℝ → ℝ) (δ : ℝ), Continuous W → (∀ z, W (-z) = W z) → 0 < δ →
      (∀ z, 1 - δ ≤ z → z ≤ 1 → W z = 0) → ∀ z, -1 ≤ z → z ≤ 1 →
        RicciFlow.MeanCurvatureFlow.HeightPotential.phi W (-z) =
          RicciFlow.MeanCurvatureFlow.HeightPotential.phi W z := by
  intro W δ hW hev hδ h0 z hz1 hz2
  have hodd : ∀ t, phiDeriv W (-t) = -phiDeriv W t := by
    intro t
    rw [phiDeriv, phiDeriv, numer_neg W hW hev, neg_sq, neg_div]
  have hI0 : IntervalIntegrable (phiDeriv W) volume 0 1 :=
    phiDeriv_intervalIntegrable hW hδ h0 (by norm_num) (by norm_num)
  have hI1 : IntervalIntegrable (phiDeriv W) volume (-1) 0 := by
    have := (IntervalIntegrable.iff_comp_neg (f := phiDeriv W) (a := 0) (b := 1)).1 hI0
    simp only [hodd, neg_zero] at this
    simpa [Pi.neg_def] using this.neg.symm
  have hI : IntervalIntegrable (phiDeriv W) volume (-1) 1 := hI1.trans hI0
  have hzero : ∫ t in (-1 : ℝ)..1, phiDeriv W t = 0 := by
    have := integral_comp_neg (a := -1) (b := 1) (phiDeriv W)
    simp only [hodd, intervalIntegral.integral_neg, neg_neg] at this
    linarith
  have hsub : ∀ a b, a ∈ uIcc (-1 : ℝ) 1 → b ∈ uIcc (-1 : ℝ) 1 →
      IntervalIntegrable (phiDeriv W) volume a b := fun a b ha hb =>
    hI.mono_set (uIcc_subset_uIcc ha hb)
  have hmz : z ∈ uIcc (-1 : ℝ) 1 := by rw [uIcc_of_le (by norm_num)]; exact ⟨hz1, hz2⟩
  have hm1 : (-1 : ℝ) ∈ uIcc (-1 : ℝ) 1 := left_mem_uIcc
  have hp1 : (1 : ℝ) ∈ uIcc (-1 : ℝ) 1 := right_mem_uIcc
  have hneg : ∫ t in -z..1, phiDeriv W t = -∫ t in (-1 : ℝ)..z, phiDeriv W t := by
    have := integral_comp_neg (a := -1) (b := z) (phiDeriv W)
    simp only [hodd, intervalIntegral.integral_neg, neg_neg] at this
    linarith
  have hadd := integral_add_adjacent_intervals (hsub _ _ hm1 hmz) (hsub _ _ hmz hp1)
  rw [phi, phi, hneg]
  linarith

/-- Both poles: `ϕ(-1) = ϕ(1) = 0`. -/
theorem phi_neg_one :
    ∀ (W : ℝ → ℝ) (δ : ℝ), Continuous W → (∀ z, W (-z) = W z) → 0 < δ →
      (∀ z, 1 - δ ≤ z → z ≤ 1 → W z = 0) →
        RicciFlow.MeanCurvatureFlow.HeightPotential.phi W (-1) = 0 := by
  intro W δ hW hev hδ h0
  rw [phi_neg W δ hW hev hδ h0 1 (by norm_num) le_rfl, phi_one]

end RicciFlow.MeanCurvatureFlow.HeightPotential
