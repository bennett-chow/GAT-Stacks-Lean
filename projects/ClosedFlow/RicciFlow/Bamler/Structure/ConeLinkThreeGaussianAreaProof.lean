/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop171StepThreeAreaBoundChildren
import RicciFlow.Bamler.Structure.Prop17LinkGaussianMass

/-! # The Gaussian half of the cone-link area bound, every `n ≥ 3`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_reg_codim_4`, lines
6038–6043 (`vol N = e^{W∞} vol S²`; only `≤` is needed). This file proves the frozen
`ConeLinkThreeGaussianAreaStatement` (`Prop171StepThreeAreaBoundChildren.lean`):

* `lintegral_max_sq_mul_exp_neg_div`: `∫_ℝ max r 0 ² e^{-r²/(4τ)} dr = τ √(4τ) √π`;
* `lintegral_splitConeDensityGen_two`: on `Z × ℝ × ℝ^k` with `n = k + 3`, the Gaussian cone
  density with a `2`-dimensional link has mass `μ(Z) e^{-W} / (4π)` on `{r > 0}` (Tonelli, the
  radial moment, the `ℝ^k` Gaussian integral and `(4πτ)^{-n/2} (4πτ)^{k/2} = (4πτ)^{-3/2}`);
* `coneLinkThreeGaussianArea`: hence mass `≤ 1` gives `μ(Z) ≤ 4π e^{W}`;
* `coneLinkThreeAreaBound_proved`: the frozen `ConeLinkThreeAreaBoundStatement`, through
  `coneLinkThreeAreaBound_of_gaussianArea`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal
universe u
namespace RicciFlow.Bamler.Structure

/-- The radial Gaussian second moment over `ℝ` with the cutoff `max r 0`:
`∫_ℝ max r 0 ² e^{-r²/(4τ)} dr = τ √(4τ) √π`. -/
theorem lintegral_max_sq_mul_exp_neg_div {τ : ℝ} (hτ : 0 < τ) :
    ∫⁻ r : ℝ, ENNReal.ofReal (max r 0 ^ 2 * Real.exp (-(4 * τ)⁻¹ * r ^ 2)) =
      ENNReal.ofReal (τ * √(4 * τ) * √Real.pi) := by
  have hb : 0 < (4 * τ)⁻¹ := by positivity
  have hpt : (fun r : ℝ => ENNReal.ofReal (max r 0 ^ 2 * Real.exp (-(4 * τ)⁻¹ * r ^ 2))) =
      (Ioi (0 : ℝ)).indicator
        (fun r => ENNReal.ofReal (r ^ 2 * Real.exp (-(4 * τ)⁻¹ * r ^ 2))) := by
    funext r
    by_cases hr : 0 < r
    · simp [hr, max_eq_left hr.le]
    · simp [hr, max_eq_right (le_of_not_gt hr)]
  rw [hpt, lintegral_indicator measurableSet_Ioi]
  have hint : IntegrableOn (fun r : ℝ => r ^ 2 * Real.exp (-(4 * τ)⁻¹ * r ^ 2)) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
    simp_rw [Real.rpow_two] at h
    exact h
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun r => by positivity),
    integral_Ioi_sq_mul_exp_neg_div hτ]

/-- **Gaussian cone mass with a `2`-dimensional link**: on `Z × ℝ × ℝ^k` with `n = k + 3`, the
density `max r 0 ² (4πτ)^{-n/2} e^{-W-(r²+|y|²)/(4τ)}` has mass `μ(Z) e^{-W} / (4π)` on
`{r > 0}` (Bamler III, lines 6038–6043, `vol N = e^{W∞} vol S²`). -/
theorem lintegral_splitConeDensityGen_two {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    [SFinite μ] {n k : ℕ} (hn : n = k + 3) (W : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ((μ.prod (volume.prod volume)).withDensity
        fun p : Z × ℝ × EuclideanSpace ℝ (Fin k) =>
          ENNReal.ofReal (splitConeDensityGen n 2 k W τ p.2.1 p.2.2)).restrict
            {p | 0 < p.2.1} univ =
      μ univ * ENNReal.ofReal (Real.exp (-W) / (4 * Real.pi)) := by
  subst hn
  have hx : 0 < 4 * Real.pi * τ := by positivity
  set c : ℝ := heatNormalizationGen (k + 3) τ * Real.exp (-W) with hc
  have hc0 : 0 ≤ c := by
    simp only [hc, heatNormalizationGen]
    positivity
  let F2 : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (max r 0 ^ 2 * Real.exp (-(4 * τ)⁻¹ * r ^ 2))
  let G : EuclideanSpace ℝ (Fin k) → ℝ≥0∞ :=
    fun u => ENNReal.ofReal (Real.exp (-(4 * τ)⁻¹ * ‖u‖ ^ 2))
  have hF2 : Measurable F2 :=
    (by fun_prop : Continuous fun r : ℝ => max r 0 ^ 2 * Real.exp (-(4 * τ)⁻¹ * r ^ 2))
      |>.measurable.ennreal_ofReal
  have hG : Measurable G :=
    (by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin k) =>
      Real.exp (-(4 * τ)⁻¹ * ‖u‖ ^ 2)).measurable.ennreal_ofReal
  have hpt : ∀ p : Z × ℝ × EuclideanSpace ℝ (Fin k),
      ENNReal.ofReal (splitConeDensityGen (k + 3) 2 k W τ p.2.1 p.2.2) =
        ENNReal.ofReal c * (F2 p.2.1 * G p.2.2) := by
    intro p
    simp only [F2, G]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc0]
    congr 1
    simp only [splitConeDensityGen, hc]
    have hexp : Real.exp (-W - (p.2.1 ^ 2 + ‖p.2.2‖ ^ 2) / (4 * τ)) =
        Real.exp (-W) * Real.exp (-(4 * τ)⁻¹ * p.2.1 ^ 2) *
          Real.exp (-(4 * τ)⁻¹ * ‖p.2.2‖ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [hexp]
    ring
  have hS : MeasurableSet {p : Z × ℝ × EuclideanSpace ℝ (Fin k) | 0 < p.2.1} :=
    measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)
  have hzero : ∀ p : Z × ℝ × EuclideanSpace ℝ (Fin k),
      {p : Z × ℝ × EuclideanSpace ℝ (Fin k) | 0 < p.2.1}.indicator
        (fun p => ENNReal.ofReal (splitConeDensityGen (k + 3) 2 k W τ p.2.1 p.2.2)) p =
      ENNReal.ofReal (splitConeDensityGen (k + 3) 2 k W τ p.2.1 p.2.2) := by
    intro p
    by_cases hp : 0 < p.2.1
    · exact indicator_of_mem (s := {p : Z × ℝ × EuclideanSpace ℝ (Fin k) | 0 < p.2.1}) hp _
    · rw [indicator_of_notMem (s := {p : Z × ℝ × EuclideanSpace ℝ (Fin k) | 0 < p.2.1}) hp,
        splitConeDensityGen, max_eq_right (not_lt.1 hp)]
      simp
  rw [Measure.restrict_apply_univ, withDensity_apply _ hS, ← lintegral_indicator hS]
  simp_rw [hzero, hpt]
  have e1 := lintegral_prod_mul (μ := μ)
    (ν := (volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin k))))
    (f := fun _ : Z => ENNReal.ofReal c) aemeasurable_const
    (g := fun q : ℝ × EuclideanSpace ℝ (Fin k) => F2 q.1 * G q.2)
    ((hF2.comp measurable_fst).mul (hG.comp measurable_snd)).aemeasurable
  have e2 := lintegral_prod_mul (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin k)))) hF2.aemeasurable hG.aemeasurable
  beta_reduce at e1 e2
  rw [e1, e2, lintegral_const,
    lintegral_max_sq_mul_exp_neg_div hτ, lintegral_exp_neg_div_sq_norm_euclidean k hτ,
    ← ENNReal.ofReal_mul (by positivity), mul_comm (ENNReal.ofReal c) (μ univ), mul_assoc,
    ← ENNReal.ofReal_mul hc0]
  congr 2
  have hpow : heatNormalizationGen (k + 3) τ * (4 * Real.pi * τ) ^ ((k : ℝ) / 2) =
      (4 * Real.pi * τ * √(4 * Real.pi * τ))⁻¹ := by
    rw [heatNormalizationGen, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, ← Real.rpow_add hx,
      show -(((k + 3 : ℕ) : ℝ) / 2) + (k : ℝ) / 2 = -(1 + 1 / 2) by push_cast; ring,
      Real.rpow_neg hx.le, Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hsq : √(4 * Real.pi * τ) = √(4 * τ) * √Real.pi := by
    rw [show 4 * Real.pi * τ = 4 * τ * Real.pi by ring, Real.sqrt_mul (by positivity)]
  have h4 : 0 < √(4 * τ) := Real.sqrt_pos.2 (by positivity)
  have hp : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  calc c * (τ * √(4 * τ) * √Real.pi * (4 * Real.pi * τ) ^ ((k : ℝ) / 2))
      = (heatNormalizationGen (k + 3) τ * (4 * Real.pi * τ) ^ ((k : ℝ) / 2)) *
          Real.exp (-W) * (τ * √(4 * τ) * √Real.pi) := by rw [hc]; ring
    _ = Real.exp (-W) / (4 * Real.pi) := by
      rw [hpow, hsq]
      field_simp

/-- **`ConeLinkThreeGaussianAreaStatement`**: if the Gaussian cone density with a
`2`-dimensional link and `n - 3` split coordinates has mass `≤ 1` on `{r > 0}`, then
`μ(Z) ≤ 4π e^{W}` (Bamler III, lines 6038–6043). -/
theorem coneLinkThreeGaussianArea : ConeLinkThreeGaussianAreaStatement.{u} := by
  intro Z _ μ _ n hn W τ hτ hmass
  rw [lintegral_splitConeDensityGen_two μ (show n = n - 3 + 3 by omega) W hτ] at hmass
  have ha : 0 < Real.exp (-W) / (4 * Real.pi) := by positivity
  rw [← ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 ha).ne')
    (Or.inl ENNReal.ofReal_ne_top)] at hmass
  refine hmass.trans_eq ?_
  rw [one_div, ← ENNReal.ofReal_inv_of_pos ha, inv_div, Real.exp_neg, div_inv_eq_mul,
    mul_comm]

/-- **`ConeLinkThreeAreaBoundStatement`**, from the cone-mass half
(`coneLinkThreeConeMass_proved`) and the Gaussian half (`coneLinkThreeGaussianArea`). -/
theorem coneLinkThreeAreaBound_proved : ConeLinkThreeAreaBoundStatement.{u} :=
  coneLinkThreeAreaBound_of_gaussianArea coneLinkThreeGaussianArea

end RicciFlow.Bamler.Structure
