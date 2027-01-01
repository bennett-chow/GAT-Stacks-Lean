/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Link Gaussian mass on the cone product (Proposition 17, `d = 3`, `k = 1`)

This file records the one-sided mass argument used in Bamler III
(arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the cone link-volume computation near line 5838),
as organized in the project notes, section
"The amount of link volume needed for the contradiction".

The macro conjugate-kernel density on `C × (0,∞) × ℝ` at age `τ`, written in polar
coordinates with the radial volume factor `r ^ 2` of a three-dimensional cone, has total
`(r, y)`-mass `exp (-W) / (4 * π)`. Hence if its mass against `μ ⊗ dr ⊗ dy` over every
truncated region is at most one, the link measure satisfies `μ univ ≤ exp W * (4 * π)`.

## Main statements

* `RicciFlow.Bamler.Structure.lintegral_gaussianConeDensity`: the closed-form value.
* `RicciFlow.Bamler.Structure.area_le_of_gaussian_cone_mass`: the link-volume bound.
-/

open MeasureTheory Set Real

namespace RicciFlow.Bamler.Structure

/-- Macro conjugate-kernel density on the cone product `C × (0,∞) × ℝ` at age `τ`
in polar coordinates, including the radial volume factor `r^2` of the 3D cone. -/
noncomputable def gaussianConeDensity (W τ r y : ℝ) : ℝ :=
  (4 * Real.pi * τ)⁻¹ ^ 2 * Real.exp (-W - (r ^ 2 + y ^ 2) / (4 * τ)) * r ^ 2

/-- The radial Gaussian second moment. -/
theorem integral_Ioi_sq_mul_exp_neg_div {τ : ℝ} (hτ : 0 < τ) :
    ∫ r in Ioi (0 : ℝ), r ^ 2 * exp (-(4 * τ)⁻¹ * r ^ 2) = τ * √(4 * τ) * √π := by
  have hb : 0 < (4 * τ)⁻¹ := by positivity
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) two_pos (by norm_num) hb
  simp_rw [Real.rpow_two] at h
  rw [h]
  have hpow : ((4 * τ)⁻¹) ^ (-(2 + 1) / 2 : ℝ) = 4 * τ * √(4 * τ) := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
      show -(-(2 + 1) / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hG : Gamma ((2 + 1) / 2) = 1 / 2 * √π := by
    rw [show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  rw [hpow, hG]
  ring

/-- The axial Gaussian integral. -/
theorem integral_exp_neg_div (τ : ℝ) :
    ∫ y : ℝ, exp (-(4 * τ)⁻¹ * y ^ 2) = √π * √(4 * τ) := by
  rw [integral_gaussian, div_inv_eq_mul, Real.sqrt_mul pi_pos.le]

/-- Pointwise splitting of the cone density into radial and axial factors. -/
theorem gaussianConeDensity_eq (W τ r y : ℝ) :
    gaussianConeDensity W τ r y =
      (4 * π * τ)⁻¹ ^ 2 * exp (-W) * (r ^ 2 * exp (-(4 * τ)⁻¹ * r ^ 2)) *
        exp (-(4 * τ)⁻¹ * y ^ 2) := by
  unfold gaussianConeDensity
  rw [show -W - (r ^ 2 + y ^ 2) / (4 * τ) =
      -W + (-(4 * τ)⁻¹ * r ^ 2) + (-(4 * τ)⁻¹ * y ^ 2) by ring, exp_add, exp_add]
  ring

/-- Closed form of the total `(r, y)`-mass of the cone density. -/
theorem lintegral_gaussianConeDensity (W : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∫⁻ q in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
        ENNReal.ofReal (gaussianConeDensity W τ q.1 q.2) ∂(volume.prod volume) =
      ENNReal.ofReal (exp (-W) / (4 * π)) := by
  set K : ℝ := (4 * π * τ)⁻¹ ^ 2 * exp (-W) with hK
  have hK0 : 0 ≤ K := by positivity
  have hb : 0 < (4 * τ)⁻¹ := by positivity
  have hsplit : ∀ q : ℝ × ℝ, ENNReal.ofReal (gaussianConeDensity W τ q.1 q.2) =
      ENNReal.ofReal (K * (q.1 ^ 2 * exp (-(4 * τ)⁻¹ * q.1 ^ 2))) *
        ENNReal.ofReal (exp (-(4 * τ)⁻¹ * q.2 ^ 2)) := by
    intro q
    rw [gaussianConeDensity_eq, ← ENNReal.ofReal_mul (by positivity), hK, mul_assoc]
  simp_rw [hsplit]
  rw [← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod_mul (f := fun r => ENNReal.ofReal (K * (r ^ 2 * exp (-(4 * τ)⁻¹ * r ^ 2))))
      (g := fun y => ENNReal.ofReal (exp (-(4 * τ)⁻¹ * y ^ 2))) (by fun_prop) (by fun_prop)]
  have hrad : IntegrableOn (fun r : ℝ => K * (r ^ 2 * exp (-(4 * τ)⁻¹ * r ^ 2))) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
    simp_rw [Real.rpow_two] at h
    exact h.const_mul K
  rw [← ofReal_integral_eq_lintegral_ofReal hrad
      (ae_of_all _ fun r => by positivity),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq hb)
      (ae_of_all _ fun y => by positivity),
    ← ENNReal.ofReal_mul (integral_nonneg fun r => by positivity),
    integral_const_mul, integral_Ioi_sq_mul_exp_neg_div hτ, integral_exp_neg_div τ]
  congr 1
  have h1 : √(4 * τ) ^ 2 = 4 * τ := Real.sq_sqrt (by positivity)
  have h2 : √π ^ 2 = π := Real.sq_sqrt pi_pos.le
  rw [show K * (τ * √(4 * τ) * √π) * (√π * √(4 * τ)) = K * τ * √(4 * τ) ^ 2 * √π ^ 2 by ring,
    h1, h2, hK]
  field_simp

/-- Tonelli factorization for an integrand depending only on the `(r, y)` coordinates. -/
theorem setLIntegral_univ_prod_snd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [SFinite ν] {F : Y → ENNReal}
    (hF : Measurable F) (T : Set Y) :
    ∫⁻ p in (univ : Set X) ×ˢ T, F p.2 ∂(μ.prod ν) = μ univ * ∫⁻ q in T, F q ∂ν := by
  rw [setLIntegral_prod (fun p : X × Y => F p.2) (hF.comp measurable_snd).aemeasurable]
  dsimp only
  rw [lintegral_const, Measure.restrict_univ, mul_comm]

/-- The truncated regions `Ioo (1 / R) R ×ˢ Ioo (-R) R`, `R = n + 2`, exhaust
`Ioi 0 ×ˢ univ`. -/
theorem iUnion_truncated_eq :
    (⋃ n : ℕ, Ioo (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) ×ˢ Ioo (-((n : ℝ) + 2)) ((n : ℝ) + 2)) =
      Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := by
  ext ⟨r, y⟩
  simp only [mem_iUnion, mem_prod, mem_Ioo, mem_Ioi, mem_univ, and_true]
  constructor
  · rintro ⟨n, ⟨h1, -⟩, -⟩
    exact lt_trans (by positivity) h1
  · intro hr
    obtain ⟨n, hn⟩ := exists_nat_gt (max (max r r⁻¹) |y|)
    have hr1 : r < n := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hr2 : r⁻¹ < n := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hy : |y| < n := lt_of_le_of_lt (le_max_right _ _) hn
    refine ⟨n, ⟨?_, by linarith⟩, ?_, ?_⟩
    · rw [one_div_lt (by positivity) hr, one_div]
      linarith
    · linarith [neg_abs_le y]
    · linarith [le_abs_self y]

theorem monotone_truncated :
    Monotone fun n : ℕ =>
      Ioo (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) ×ˢ Ioo (-((n : ℝ) + 2)) ((n : ℝ) + 2) := by
  intro m n hmn
  have h : (m : ℝ) + 2 ≤ n + 2 := by gcongr
  exact prod_mono (Ioo_subset_Ioo (one_div_le_one_div_of_le (by positivity) h) h)
    (Ioo_subset_Ioo (by linarith) h)

theorem area_le_of_gaussian_cone_mass {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) [MeasureTheory.SFinite μ] {W τ : ℝ} (hτ : 0 < τ)
    (hmass : ∀ R : ℝ, 1 < R →
      ∫⁻ p in Set.univ ×ˢ (Set.Ioo (1 / R) R ×ˢ Set.Ioo (-R) R),
        ENNReal.ofReal (gaussianConeDensity W τ p.2.1 p.2.2)
        ∂(μ.prod (MeasureTheory.volume.prod MeasureTheory.volume)) ≤ 1) :
    μ Set.univ ≤ ENNReal.ofReal (Real.exp W * (4 * Real.pi)) := by
  set F : ℝ × ℝ → ENNReal := fun q => ENNReal.ofReal (gaussianConeDensity W τ q.1 q.2)
    with hFdef
  have hF : Measurable F := by
    simp only [hFdef, gaussianConeDensity]
    fun_prop
  have hn : ∀ n : ℕ, μ univ * ∫⁻ q in Ioo (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) ×ˢ
      Ioo (-((n : ℝ) + 2)) ((n : ℝ) + 2), F q ∂(volume.prod volume) ≤ 1 := by
    intro n
    rw [← setLIntegral_univ_prod_snd μ _ hF]
    exact hmass _ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hlim : μ univ * ENNReal.ofReal (exp (-W) / (4 * π)) ≤ 1 := by
    rw [← lintegral_gaussianConeDensity W hτ, ← iUnion_truncated_eq,
      setLIntegral_iUnion_of_directed _ monotone_truncated.directed_le, ENNReal.mul_iSup]
    exact iSup_le hn
  have ha : 0 < exp (-W) / (4 * π) := by positivity
  rw [← ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 ha).ne')
    (Or.inl ENNReal.ofReal_ne_top)] at hlim
  refine hlim.trans_eq ?_
  rw [one_div, ← ENNReal.ofReal_inv_of_pos ha, inv_div, exp_neg, div_inv_eq_mul, mul_comm]

end RicciFlow.Bamler.Structure
