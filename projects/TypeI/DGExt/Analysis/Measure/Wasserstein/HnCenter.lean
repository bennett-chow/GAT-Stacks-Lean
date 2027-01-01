/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DGExt.Analysis.Measure.Wasserstein.Variance

/-!
# Metric-measure `H_n`-center existence and diameter bound

This file proves the general metric-measure core of Bamler, *Entropy and heat kernel bounds on a
Ricci flow background*, arXiv:2008.07093v3, Proposition 3.12 (`Prop_exist_H-center`):

1. `exists_variance_dirac_le_of_varianceSelf_le`: if `Var(ν) ≤ C` with `C < ⊤`, then there exists
   a point `z` such that `Var(δ_z, ν) ≤ C`.
2. `dist_le_two_sqrt_of_variance_dirac_le`: if `Var(δ_{z₁}, ν) ≤ r` and `Var(δ_{z₂}, ν) ≤ r`,
   then `dist z₁ z₂ ≤ 2 √r`.

Both hold unconditionally for every probability measure on a second-countable pseudometric space
and are used to discharge `GenericTypeI.Pending.bamEntropy_prop3_12` from `bamEntropy_cor3_8`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory ENNReal Set
open scoped ENNReal

namespace DifferentialGeometry

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- If a probability measure `ν` has self-variance `Var(ν) ≤ C` with `C ≠ ⊤`, then there exists
a point `z : X` with `Var(δ_z, ν) ≤ C`. -/
theorem exists_variance_dirac_le_of_varianceSelf_le
    (ν : ProbabilityMeasure X) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hvar : varianceSelf ν ≤ C) :
    ∃ z : X, variance (diracProba z) ν ≤ C := by
  by_contra hno
  push Not at hno
  let f : X → ℝ≥0∞ := fun z => variance (diracProba z) ν
  have hf_eq : f = fun z => ∫⁻ y, distSqKernel z y ∂(ν : Measure X) := by
    funext z
    exact variance_dirac_left z ν
  have hf_meas : Measurable f := by
    rw [hf_eq]
    exact measurable_distSqKernel.lintegral_prod_right
  have hf_gt : ∀ z : X, C < f z := hno
  -- Cover `X` by the countably many measurable sets `A n = {z | C + 1/(n+1) ≤ f z}`.
  let A : ℕ → Set X := fun n => {z : X | C + ((n : ℝ≥0∞) + 1)⁻¹ ≤ f z}
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := fun n =>
    measurableSet_le measurable_const hf_meas
  have hcov : (Set.univ : Set X) = ⋃ n : ℕ, A n := by
    ext z
    simp only [mem_univ, mem_iUnion, true_iff, A, mem_ofPred_eq]
    have hlt : C < f z := hf_gt z
    obtain ⟨n, hn⟩ : ∃ n : ℕ, C + ((n : ℝ≥0∞) + 1)⁻¹ ≤ f z := by
      rcases eq_or_ne (f z) ⊤ with htop | hfin
      · exact ⟨0, by simp [htop]⟩
      · have hpos : 0 < (f z).toReal - C.toReal := by
          have hltR : C.toReal < (f z).toReal := ENNReal.toReal_strict_mono hfin hlt
          linarith
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
        refine ⟨n, ?_⟩
        have h1 : ((n : ℝ≥0∞) + 1)⁻¹ = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
          have hpos' : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          rw [one_div, ENNReal.ofReal_inv_of_pos hpos',
            ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one,
            ENNReal.ofReal_natCast, ENNReal.ofReal_one]
        rw [h1, ← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_toReal hfin,
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    exact ⟨n, hn⟩
  -- Some `A n` has strictly positive `ν`-measure.
  have hex_pos : ∃ n : ℕ, 0 < (ν : Measure X) (A n) := by
    by_contra hall0
    push Not at hall0
    have hzero : (ν : Measure X) Set.univ = 0 := by
      rw [hcov]
      exact measure_iUnion_null fun n => le_antisymm (hall0 n) bot_le
    have hone : (ν : Measure X) Set.univ = 1 := measure_univ
    rw [hone] at hzero
    exact one_ne_zero hzero
  obtain ⟨n, hAn_pos⟩ := hex_pos
  -- Split `∫⁻ z, f z ∂ν` over `A n` and `(A n)ᶜ`.
  have hsplit : ∫⁻ z, f z ∂(ν : Measure X) =
      (∫⁻ z in A n, f z ∂(ν : Measure X)) + ∫⁻ z in (A n)ᶜ, f z ∂(ν : Measure X) :=
    (lintegral_add_compl f (hA_meas n)).symm
  have hpart1 : (C + ((n : ℝ≥0∞) + 1)⁻¹) * (ν : Measure X) (A n) ≤
      ∫⁻ z in A n, f z ∂(ν : Measure X) := by
    calc
      (C + ((n : ℝ≥0∞) + 1)⁻¹) * (ν : Measure X) (A n)
          = ∫⁻ _z in A n, (C + ((n : ℝ≥0∞) + 1)⁻¹) ∂(ν : Measure X) := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ z in A n, f z ∂(ν : Measure X) :=
            setLIntegral_mono_ae hf_meas.aemeasurable (ae_of_all _ fun z hz => hz)
  have hpart2 : C * (ν : Measure X) (A n)ᶜ ≤ ∫⁻ z in (A n)ᶜ, f z ∂(ν : Measure X) := by
    calc
      C * (ν : Measure X) (A n)ᶜ
          = ∫⁻ _z in (A n)ᶜ, C ∂(ν : Measure X) := by rw [setLIntegral_const]
      _ ≤ ∫⁻ z in (A n)ᶜ, f z ∂(ν : Measure X) :=
            setLIntegral_mono_ae hf_meas.aemeasurable (ae_of_all _ fun z _ => (hf_gt z).le)
  have hsum_meas : (ν : Measure X) (A n) + (ν : Measure X) (A n)ᶜ = 1 := by
    rw [measure_add_measure_compl (hA_meas n), measure_univ]
  have hinv_pos : (0 : ℝ≥0∞) < ((n : ℝ≥0∞) + 1)⁻¹ := by
    refine ENNReal.inv_pos.mpr ?_
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩
  have hprod_pos : 0 < ((n : ℝ≥0∞) + 1)⁻¹ * (ν : Measure X) (A n) :=
    ENNReal.mul_pos hinv_pos.ne' hAn_pos.ne'
  have hC_lt : C < (C + ((n : ℝ≥0∞) + 1)⁻¹) * (ν : Measure X) (A n) +
      C * (ν : Measure X) (A n)ᶜ := by
    have hrw : (C + ((n : ℝ≥0∞) + 1)⁻¹) * (ν : Measure X) (A n) +
        C * (ν : Measure X) (A n)ᶜ =
        C + ((n : ℝ≥0∞) + 1)⁻¹ * (ν : Measure X) (A n) := by
      rw [add_mul, add_right_comm, ← mul_add, hsum_meas, mul_one]
    rw [hrw]
    exact ENNReal.lt_add_right hC hprod_pos.ne'
  have hvar_eq : varianceSelf ν = ∫⁻ z, f z ∂(ν : Measure X) := by
    rw [varianceSelf_eq, variance, hf_eq]
  have hgt : C < varianceSelf ν := by
    rw [hvar_eq, hsplit]
    exact hC_lt.trans_le (add_le_add hpart1 hpart2)
  exact not_le_of_gt hgt hvar

/-- Diameter bound for `H_n`-centers: if `Var(δ_{z₁}, ν) ≤ ENNReal.ofReal r` and
`Var(δ_{z₂}, ν) ≤ ENNReal.ofReal r`, then `dist z₁ z₂ ≤ 2 * Real.sqrt r`. -/
theorem dist_le_two_sqrt_of_variance_dirac_le
    (ν : ProbabilityMeasure X) (z₁ z₂ : X) (r : ℝ)
    (h₁ : variance (diracProba z₁) ν ≤ ENNReal.ofReal r)
    (h₂ : variance (diracProba z₂) ν ≤ ENNReal.ofReal r) :
    dist z₁ z₂ ≤ 2 * Real.sqrt r := by
  have hfirst_le : ∀ z : X, variance (diracProba z) ν ≤ ENNReal.ofReal r →
      (∫⁻ y, ENNReal.ofReal (dist z y) ∂(ν : Measure X)) ≤ ENNReal.ofReal (Real.sqrt r) := by
    intro z hz
    have hmeas : Measurable (fun y : X => ENNReal.ofReal (dist z y)) :=
      ENNReal.measurable_ofReal.comp (continuous_const.dist continuous_id).measurable
    have hcs := lintegral_sq_le_lintegral_sq (ρ := (ν : Measure X)) hmeas.aemeasurable
    have hsq_eq : (∫⁻ y, ENNReal.ofReal (dist z y) ^ 2 ∂(ν : Measure X)) =
        variance (diracProba z) ν := by
      rw [variance_dirac_left]
      congr 1 with y
      unfold distSqKernel
      exact (ENNReal.ofReal_pow dist_nonneg 2).symm
    have hsq_le : (∫⁻ y, ENNReal.ofReal (dist z y) ∂(ν : Measure X)) ^ 2 ≤
        ENNReal.ofReal (Real.sqrt r) ^ 2 := by
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg r) 2]
      have hsr : Real.sqrt r ^ 2 = max r 0 := by
        rcases le_total 0 r with hr | hr
        · rw [Real.sq_sqrt hr, max_eq_left hr]
        · rw [Real.sqrt_eq_zero_of_nonpos hr, zero_pow two_ne_zero, max_eq_right hr]
      rw [hsr, ENNReal.ofReal_max]
      have hr0 : ENNReal.ofReal r ≤ max (ENNReal.ofReal r) 0 := le_max_left _ _
      simpa only [ENNReal.ofReal_zero] using (hcs.trans_eq hsq_eq).trans (hz.trans hr0)
    have hrpow : ((∫⁻ y, ENNReal.ofReal (dist z y) ∂(ν : Measure X)) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≤
        (ENNReal.ofReal (Real.sqrt r) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      rwa [ENNReal.rpow_ofNat, ENNReal.rpow_ofNat]
    simpa only [← ENNReal.rpow_mul, show (2 : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num,
      ENNReal.rpow_one] using hrpow
  have hI1 := hfirst_le z₁ h₁
  have hI2 := hfirst_le z₂ h₂
  have hmeas1 : Measurable (fun y : X => ENNReal.ofReal (dist z₁ y)) :=
    ENNReal.measurable_ofReal.comp (continuous_const.dist continuous_id).measurable
  have hmeas2 : Measurable (fun y : X => ENNReal.ofReal (dist z₂ y)) :=
    ENNReal.measurable_ofReal.comp (continuous_const.dist continuous_id).measurable
  have htri : ENNReal.ofReal (dist z₁ z₂) ≤ ENNReal.ofReal (2 * Real.sqrt r) := by
    calc
      ENNReal.ofReal (dist z₁ z₂)
          = ∫⁻ _y, ENNReal.ofReal (dist z₁ z₂) ∂(ν : Measure X) := by
            rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ y, (ENNReal.ofReal (dist z₁ y) + ENNReal.ofReal (dist z₂ y)) ∂(ν : Measure X) := by
            refine lintegral_mono fun y => ?_
            rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg]
            exact ENNReal.ofReal_le_ofReal (dist_triangle_right z₁ z₂ y)
      _ = (∫⁻ y, ENNReal.ofReal (dist z₁ y) ∂(ν : Measure X)) +
            ∫⁻ y, ENNReal.ofReal (dist z₂ y) ∂(ν : Measure X) :=
            lintegral_add_left hmeas1 _
      _ ≤ ENNReal.ofReal (Real.sqrt r) + ENNReal.ofReal (Real.sqrt r) :=
            add_le_add hI1 hI2
      _ = ENNReal.ofReal (2 * Real.sqrt r) := by
            rw [← ENNReal.ofReal_add (Real.sqrt_nonneg r) (Real.sqrt_nonneg r), two_mul]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htri

end DifferentialGeometry
