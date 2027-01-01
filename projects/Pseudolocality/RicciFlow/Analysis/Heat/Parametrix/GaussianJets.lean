/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Actual coarse Gaussian derivatives

Bounded actual phase and amplitude jets on an open positive-time domain yield
full tensor estimates for h^a exp(-S/h) A, retaining exp(-S/(2h)). No eikonal,
zeroth-order phase bound, or supplied Gaussian derivative bound is assumed.
All scalar powers, product derivatives, and exponential composition are proved
using the actual input functions. This does not construct a geometric phase,
cutoff residual, generic causal extension, or heat kernel.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace HeatParametrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_time_rpow_jet (a : ℝ) (n : ℕ) {x : E × ℝ} (hx : 0 < x.2) :
    ‖iteratedFDeriv ℝ n (fun z : E × ℝ => z.2 ^ a) x‖ ≤
      |(descPochhammer ℝ n).eval a| * x.2 ^ (a - n) := by
  let H : E × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ E ℝ
  have hf : ContDiffOn ℝ n (fun t : ℝ => t ^ a) (Ioi 0) :=
    contDiffOn_id.rpow_const_of_ne (fun _ ht => ne_of_gt ht)
  have hU : IsOpen (H ⁻¹' Ioi 0) := isOpen_Ioi.preimage H.continuous
  have heq := H.iteratedFDerivWithin_comp_right hf isOpen_Ioi.uniqueDiffOn
    hU.uniqueDiffOn hx (i := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen n hU hx,
    iteratedFDerivWithin_of_isOpen n isOpen_Ioi hx] at heq
  change iteratedFDeriv ℝ n (fun z : E × ℝ => z.2 ^ a) x = _ at heq
  rw [heq]
  calc
    ‖(iteratedFDeriv ℝ n (fun t : ℝ => t ^ a) (H x)).compContinuousLinearMap
        (fun _ => H)‖ ≤ ‖iteratedFDeriv ℝ n (fun t : ℝ => t ^ a) (H x)‖ * ‖H‖ ^ n := by
      simpa using ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (iteratedFDeriv ℝ n (fun t : ℝ => t ^ a) (H x)) (fun _ : Fin n => H)
    _ ≤ ‖iteratedFDeriv ℝ n (fun t : ℝ => t ^ a) (H x)‖ := by
      apply mul_le_of_le_one_right (norm_nonneg _)
      exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ E ℝ)
    _ = |(descPochhammer ℝ n).eval a| * x.2 ^ (a - n) := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
        Real.iter_deriv_rpow_const, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        ]
      change |(descPochhammer ℝ n).eval a| * |x.2 ^ (a - n)| = _
      rw [abs_of_pos (Real.rpow_pos_of_pos hx _)]

private theorem norm_exp_comp_jet (f : E → ℝ) (U : Set E) (hU : IsOpen U)
    (n : ℕ) (hf : ContDiffOn ℝ n f U) {x : E} (hx : x ∈ U) (D : ℝ)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (fun z => Real.exp (f z)) x‖ ≤
      n.factorial * Real.exp (f x) * D ^ n := by
  have he (i : ℕ) : ‖iteratedFDeriv ℝ i Real.exp (f x)‖ = Real.exp (f x) := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hi := congrFun (iteratedDeriv_exp_const_mul i 1) (f x)
    simp only [one_mul, one_pow] at hi
    rw [hi, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h := norm_iteratedFDerivWithin_comp_le
    (g := Real.exp) (f := f) (s := U) (t := univ)
    Real.contDiff_exp.contDiffOn hf le_rfl uniqueDiffOn_univ hU.uniqueDiffOn
    (fun _ _ => mem_univ _) hx (C := Real.exp (f x)) (D := D)
    (fun i _ => by rw [iteratedFDerivWithin_univ, he])
    (fun i hi hn => by rw [iteratedFDerivWithin_of_isOpen i hU hx]; exact hD i hi hn)
  simpa only [iteratedFDerivWithin_of_isOpen n hU hx, Function.comp_def] using h

private theorem norm_time_rpow_jet_scaled (a : ℝ) (n : ℕ) {x : E × ℝ}
    (hx : 0 < x.2) :
    ‖iteratedFDeriv ℝ n (fun z : E × ℝ => z.2 ^ a) x‖ ≤
      |(descPochhammer ℝ n).eval a| * x.2 ^ a * (x.2⁻¹) ^ n := by
  simpa only [Real.rpow_sub_natCast hx.ne', div_eq_mul_inv, inv_pow, mul_assoc]
    using norm_time_rpow_jet a n hx

private theorem norm_mul_jet {F : Type*} [NormedRing F] [NormedAlgebra ℝ F]
    {U : Set E} (hU : IsOpen U) {f g : E → F} {q n : ℕ}
    (hf : ContDiffOn ℝ q f U) (hg : ContDiffOn ℝ q g U) (hn : n ≤ q)
    {x : E} (hx : x ∈ U) :
    ‖iteratedFDeriv ℝ n (fun z => f z * g z) x‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ := by
  have h := norm_iteratedFDerivWithin_mul_le hf hg hU.uniqueDiffOn hx
    (show (n : ℕ∞ω) ≤ q by exact_mod_cast hn)
  simpa only [iteratedFDerivWithin_of_isOpen _ hU hx] using h

private def phaseCoeff (M : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
    |(descPochhammer ℝ (n - i)).eval (-1)| * (if i = 0 then 1 else M)

private theorem phaseCoeff_nonneg {M : ℝ} (hM : 0 ≤ M) (n : ℕ) : 0 ≤ phaseCoeff M n := by
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
  split_ifs <;> positivity

private theorem norm_phase_jet {U : Set (E × ℝ)} (hU : IsOpen U) {S : E × ℝ → ℝ}
    {q n : ℕ} (hS : ContDiffOn ℝ q S U) (hn : n ≤ q)
    (htime : ∀ z ∈ U, 0 < z.2) {x : E × ℝ} (hx : x ∈ U) (hx1 : x.2 ≤ 1)
    (hS0 : 0 ≤ S x) {M : ℝ} (hM : 0 ≤ M)
    (hjets : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i S x‖ ≤ M) :
    ‖iteratedFDeriv ℝ n (fun z => -S z / z.2) x‖ ≤
      phaseCoeff M n * (x.2⁻¹) ^ n * (1 + S x / x.2) := by
  have ht : 0 < x.2 := htime x hx
  have hH : 1 ≤ x.2⁻¹ := (one_le_inv₀ ht).mpr hx1
  have hH0 : 0 ≤ x.2⁻¹ := (inv_pos.mpr ht).le
  have hR : 0 ≤ S x / x.2 := div_nonneg hS0 ht.le
  have hi : ContDiffOn ℝ q (fun z : E × ℝ => z.2 ^ (-1 : ℝ)) U :=
    contDiffOn_snd.rpow_const_of_ne (fun z hz => (htime z hz).ne')
  have hh := norm_mul_jet hU hS hi hn hx
  have heq : (fun z : E × ℝ => -S z / z.2) =
      -(fun z : E × ℝ => S z * z.2 ^ (-1 : ℝ)) := by
    funext z
    simp [Real.rpow_neg_one, div_eq_mul_inv]
  rw [heq, iteratedFDeriv_neg, Pi.neg_apply, norm_neg]
  apply hh.trans
  unfold phaseCoeff
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hiRange
  have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hiRange)
  have htimejet := norm_time_rpow_jet_scaled (-1) (n - i) ht
  rw [Real.rpow_neg_one] at htimejet
  calc
    (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i S x‖ *
        ‖iteratedFDeriv ℝ (n - i) (fun z : E × ℝ => z.2 ^ (-1 : ℝ)) x‖
      ≤ (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i S x‖ *
          (|(descPochhammer ℝ (n - i)).eval (-1)| * x.2⁻¹ * (x.2⁻¹) ^ (n - i)) := by
            gcongr
    _ ≤ ((n.choose i : ℝ) * |(descPochhammer ℝ (n - i)).eval (-1)| *
          (if i = 0 then 1 else M)) * (x.2⁻¹) ^ n * (1 + S x / x.2) := by
      by_cases hi0 : i = 0
      · subst i
        simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg hS0,
          Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, ite_true, mul_one]
        rw [div_eq_mul_inv]
        nlinarith [mul_nonneg (abs_nonneg ((descPochhammer ℝ n).eval (-1)))
          (pow_nonneg hH0 n)]
      · have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
        have hp : x.2⁻¹ * (x.2⁻¹) ^ (n - i) ≤ (x.2⁻¹) ^ n := by
          rw [← pow_succ']
          exact pow_le_pow_right₀ hH (by omega)
        have hj := hjets i hi1 hin
        simp only [ite_eq_right hi0]
        calc
          _ ≤ (n.choose i : ℝ) * M *
              (|(descPochhammer ℝ (n - i)).eval (-1)| * x.2⁻¹ * (x.2⁻¹) ^ (n - i)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg _)) (by positivity)
          _ ≤ (n.choose i : ℝ) * M *
              (|(descPochhammer ℝ (n - i)).eval (-1)| * (x.2⁻¹) ^ n) := by
                apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) hM)
                simpa only [mul_assoc] using
                  mul_le_mul_of_nonneg_left hp (abs_nonneg ((descPochhammer ℝ (n - i)).eval (-1)))
          _ ≤ _ := by
            have hnon : 0 ≤ (n.choose i : ℝ) * M *
                (|(descPochhammer ℝ (n - i)).eval (-1)| * (x.2⁻¹) ^ n) := by positivity
            nlinarith [mul_nonneg hnon hR]

private theorem polynomial_gaussian_absorption {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    (1 + R) ^ n * Real.exp (-R) ≤
      (2 : ℝ) ^ n * n.factorial * Real.exp (1 / 2) * Real.exp (-R / 2) := by
  let z := (1 + R) / 2
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hp := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp z hz n)
  have he : Real.exp z * Real.exp (-R) = Real.exp (1 / 2) * Real.exp (-R / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [z]
    ring
  calc
    (1 + R) ^ n * Real.exp (-R) = (2 : ℝ) ^ n * z ^ n * Real.exp (-R) := by
      rw [← mul_pow]
      congr 2
      dsimp [z]
      ring
    _ ≤ (2 : ℝ) ^ n * (Real.exp z * n.factorial) * Real.exp (-R) := by gcongr
    _ = (2 : ℝ) ^ n * n.factorial * (Real.exp z * Real.exp (-R)) := by ring
    _ = _ := by rw [he]; ring

private def phaseScale (M : ℝ) (q : ℕ) : ℝ :=
  1 + ∑ i ∈ Finset.range (q + 1), phaseCoeff M i

private theorem phaseScale_ge_one {M : ℝ} (hM : 0 ≤ M) (q : ℕ) : 1 ≤ phaseScale M q := by
  unfold phaseScale
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => phaseCoeff_nonneg hM i)

private theorem phaseCoeff_le_scale {M : ℝ} (hM : 0 ≤ M) {n q : ℕ} (hn : n ≤ q) :
    phaseCoeff M n ≤ phaseScale M q := by
  have hh := Finset.single_le_sum (fun i (_ : i ∈ Finset.range (q + 1)) =>
    phaseCoeff_nonneg hM i) (show n ∈ Finset.range (q + 1) by simp; omega)
  exact hh.trans (by unfold phaseScale; linarith)

private def expCoeff (M : ℝ) (q n : ℕ) : ℝ :=
  n.factorial * (phaseScale M q) ^ n * ((2 : ℝ) ^ n * n.factorial * Real.exp (1 / 2))

private theorem expCoeff_nonneg {M : ℝ} (hM : 0 ≤ M) (q n : ℕ) : 0 ≤ expCoeff M q n := by
  unfold expCoeff
  have hb := phaseScale_ge_one hM q
  positivity

private theorem norm_gaussian_jet {U : Set (E × ℝ)} (hU : IsOpen U) {S : E × ℝ → ℝ}
    {q n : ℕ} (hS : ContDiffOn ℝ q S U) (hn : n ≤ q)
    (htime : ∀ z ∈ U, 0 < z.2) {x : E × ℝ} (hx : x ∈ U) (hx1 : x.2 ≤ 1)
    (hS0 : 0 ≤ S x) {M : ℝ} (hM : 0 ≤ M)
    (hjets : ∀ i, 1 ≤ i → i ≤ q → ‖iteratedFDeriv ℝ i S x‖ ≤ M) :
    ‖iteratedFDeriv ℝ n (fun z => Real.exp (-S z / z.2)) x‖ ≤
      expCoeff M q n * (x.2⁻¹) ^ n * Real.exp (-(S x / x.2) / 2) := by
  have ht : 0 < x.2 := htime x hx
  have hH0 : 0 ≤ x.2⁻¹ := (inv_pos.mpr ht).le
  have hR : 0 ≤ S x / x.2 := div_nonneg hS0 ht.le
  have hB : 1 ≤ phaseScale M q := phaseScale_ge_one hM q
  have hBR : 1 ≤ phaseScale M q * (1 + S x / x.2) := by nlinarith
  have hphase : ContDiffOn ℝ n (fun z => -S z / z.2) U :=
    (hS.neg.div contDiffOn_snd (fun z hz => (htime z hz).ne')).of_le (by exact_mod_cast hn)
  have he := norm_exp_comp_jet _ U hU n hphase hx
    (phaseScale M q * (1 + S x / x.2) * x.2⁻¹) (by
      intro i hi hin
      have hip := norm_phase_jet hU hS (hin.trans hn) htime hx hx1 hS0 hM
        (fun j hj hjn => hjets j hj (hjn.trans (hin.trans hn)))
      calc
        ‖iteratedFDeriv ℝ i (fun z => -S z / z.2) x‖
            ≤ phaseCoeff M i * (x.2⁻¹) ^ i * (1 + S x / x.2) := hip
        _ ≤ (phaseScale M q * (1 + S x / x.2)) * (x.2⁻¹) ^ i := by
          have hle := phaseCoeff_le_scale hM (hin.trans hn)
          nlinarith [mul_nonneg (sub_nonneg.mpr hle)
            (mul_nonneg (pow_nonneg hH0 i) (by linarith : 0 ≤ 1 + S x / x.2))]
        _ ≤ (phaseScale M q * (1 + S x / x.2)) ^ i * (x.2⁻¹) ^ i :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ hBR (by omega)) (pow_nonneg hH0 i)
        _ = _ := (mul_pow _ _ _).symm)
  have habs := polynomial_gaussian_absorption hR n
  calc
    ‖iteratedFDeriv ℝ n (fun z => Real.exp (-S z / z.2)) x‖ ≤
        n.factorial * Real.exp (-S x / x.2) *
          (phaseScale M q * (1 + S x / x.2) * x.2⁻¹) ^ n := he
    _ = (n.factorial * (phaseScale M q) ^ n * (x.2⁻¹) ^ n) *
        ((1 + S x / x.2) ^ n * Real.exp (-(S x / x.2))) := by
      rw [neg_div, mul_pow, mul_pow]
      ring
    _ ≤ (n.factorial * (phaseScale M q) ^ n * (x.2⁻¹) ^ n) *
        ((2 : ℝ) ^ n * n.factorial * Real.exp (1 / 2) *
          Real.exp (-(S x / x.2) / 2)) := by gcongr
    _ = _ := by unfold expCoeff; ring

private def ampCoeff (a M : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * |(descPochhammer ℝ i).eval a| * M

private theorem ampCoeff_nonneg (a : ℝ) {M : ℝ} (hM : 0 ≤ M) (n : ℕ) :
    0 ≤ ampCoeff a M n := by
  apply Finset.sum_nonneg
  intro i _
  positivity

private theorem norm_rpow_amplitude_jet {U : Set (E × ℝ)} (hU : IsOpen U)
    {A : E × ℝ → ℝ} {q n : ℕ} (hA : ContDiffOn ℝ q A U) (hn : n ≤ q)
    (htime : ∀ z ∈ U, 0 < z.2) {x : E × ℝ} (hx : x ∈ U) (hx1 : x.2 ≤ 1)
    (a : ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hjets : ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i A x‖ ≤ M) :
    ‖iteratedFDeriv ℝ n (fun z => z.2 ^ a * A z) x‖ ≤
      ampCoeff a M n * x.2 ^ a * (x.2⁻¹) ^ n := by
  have ht : 0 < x.2 := htime x hx
  have hH : 1 ≤ x.2⁻¹ := (one_le_inv₀ ht).mpr hx1
  have ht0 : 0 ≤ x.2 ^ a := (Real.rpow_pos_of_pos ht a).le
  have hp : ContDiffOn ℝ q (fun z : E × ℝ => z.2 ^ a) U :=
    contDiffOn_snd.rpow_const_of_ne (fun z hz => (htime z hz).ne')
  apply (norm_mul_jet hU hp hA hn hx).trans
  unfold ampCoeff
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hib := norm_time_rpow_jet_scaled a i ht
  have hab := hjets (n - i) (Nat.sub_le _ _)
  have hip : (x.2⁻¹) ^ i ≤ (x.2⁻¹) ^ n := pow_le_pow_right₀ hH hin
  calc
    (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z : E × ℝ => z.2 ^ a) x‖ *
        ‖iteratedFDeriv ℝ (n - i) A x‖
      ≤ (n.choose i : ℝ) *
          (|(descPochhammer ℝ i).eval a| * x.2 ^ a * (x.2⁻¹) ^ i) * M := by gcongr
    _ ≤ (n.choose i : ℝ) *
          (|(descPochhammer ℝ i).eval a| * x.2 ^ a * (x.2⁻¹) ^ n) * M := by gcongr
    _ = _ := by ring

private def gaussianCoeff (a M : ℝ) (q n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
    ampCoeff a M i * expCoeff M q (n - i)

private theorem gaussianCoeff_nonneg (a : ℝ) {M : ℝ} (hM : 0 ≤ M) (q n : ℕ) :
    0 ≤ gaussianCoeff a M q n := by
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ampCoeff_nonneg a hM i))
    (expCoeff_nonneg hM q (n - i))

private theorem norm_gaussian_amplitude_jet {U : Set (E × ℝ)} (hU : IsOpen U)
    {S A : E × ℝ → ℝ} {q n : ℕ} (hS : ContDiffOn ℝ q S U)
    (hA : ContDiffOn ℝ q A U) (hn : n ≤ q)
    (htime : ∀ z ∈ U, 0 < z.2) {x : E × ℝ} (hx : x ∈ U) (hx1 : x.2 ≤ 1)
    (a : ℝ) (hS0 : 0 ≤ S x) {M : ℝ} (hM : 0 ≤ M)
    (hSjets : ∀ i, 1 ≤ i → i ≤ q → ‖iteratedFDeriv ℝ i S x‖ ≤ M)
    (hAjets : ∀ i, i ≤ q → ‖iteratedFDeriv ℝ i A x‖ ≤ M) :
    ‖iteratedFDeriv ℝ n (fun z => z.2 ^ a * Real.exp (-S z / z.2) * A z) x‖ ≤
      gaussianCoeff a M q n * x.2 ^ (a - n) * Real.exp (-(S x / x.2) / 2) := by
  have ht : 0 < x.2 := htime x hx
  have hp : ContDiffOn ℝ q (fun z : E × ℝ => z.2 ^ a * A z) U :=
    (contDiffOn_snd.rpow_const_of_ne (fun z hz => (htime z hz).ne')).mul hA
  have hg : ContDiffOn ℝ q (fun z => Real.exp (-S z / z.2)) U :=
    (hS.neg.div contDiffOn_snd (fun z hz => (htime z hz).ne')).exp
  have heq : (fun z : E × ℝ => z.2 ^ a * Real.exp (-S z / z.2) * A z) =
      (fun z => (z.2 ^ a * A z) * Real.exp (-S z / z.2)) := by funext z; ring
  rw [heq]
  apply (norm_mul_jet hU hp hg hn hx).trans
  unfold gaussianCoeff
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hbA := norm_rpow_amplitude_jet hU hA (hin.trans hn) htime hx hx1 a hM
    (fun j hj => hAjets j (hj.trans (hin.trans hn)))
  have hamp0 := ampCoeff_nonneg a hM i
  have hbG := norm_gaussian_jet hU hS ((Nat.sub_le n i).trans hn) htime hx hx1 hS0 hM hSjets
  calc
    (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z => z.2 ^ a * A z) x‖ *
        ‖iteratedFDeriv ℝ (n - i) (fun z => Real.exp (-S z / z.2)) x‖
      ≤ (n.choose i : ℝ) * (ampCoeff a M i * x.2 ^ a * (x.2⁻¹) ^ i) *
          (expCoeff M q (n - i) * (x.2⁻¹) ^ (n - i) *
            Real.exp (-(S x / x.2) / 2)) := by
              apply mul_le_mul (mul_le_mul_of_nonneg_left hbA (Nat.cast_nonneg _)) hbG
                (norm_nonneg _) (by positivity)
    _ = ((n.choose i : ℝ) * ampCoeff a M i * expCoeff M q (n - i)) *
        x.2 ^ (a - n) * Real.exp (-(S x / x.2) / 2) := by
      rw [Real.rpow_sub_natCast ht.ne', div_eq_mul_inv, inv_pow,
        ← Nat.add_sub_of_le hin, pow_add]
      simp only [Nat.add_sub_cancel_left]
      ring

/-- Actual coarse full-tensor Gaussian jets from bounded input phase/amplitude jets.
The phase may depend on every coordinate, including time. -/
theorem exists_gaussian_jet_bound {U : Set (E × ℝ)} (hU : IsOpen U)
    {S A : E × ℝ → ℝ} {q : ℕ} (hS : ContDiffOn ℝ q S U)
    (hA : ContDiffOn ℝ q A U) (htime : ∀ z ∈ U, 0 < z.2)
    (hS0 : ∀ z ∈ U, 0 ≤ S z) (a : ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hSjets : ∀ x ∈ U, ∀ i, 1 ≤ i → i ≤ q → ‖iteratedFDeriv ℝ i S x‖ ≤ M)
    (hAjets : ∀ x ∈ U, ∀ i, i ≤ q → ‖iteratedFDeriv ℝ i A x‖ ≤ M) :
    ∃ C ≥ 0, ∀ x ∈ U, x.2 ≤ 1 → ∀ n : ℕ, n ≤ q →
      ‖iteratedFDeriv ℝ n (fun z => z.2 ^ a * Real.exp (-S z / z.2) * A z) x‖ ≤
        C * x.2 ^ (a - n) * Real.exp (-(S x / x.2) / 2) := by
  let C := ∑ n ∈ Finset.range (q + 1), gaussianCoeff a M q n
  have hC : 0 ≤ C := Finset.sum_nonneg fun n _ => gaussianCoeff_nonneg a hM q n
  refine ⟨C, hC, ?_⟩
  intro x hx hx1 n hn
  apply (norm_gaussian_amplitude_jet hU hS hA hn htime hx hx1 a (hS0 x hx) hM
    (hSjets x hx) (hAjets x hx)).trans
  have hnC : gaussianCoeff a M q n ≤ C :=
    Finset.single_le_sum (fun i (_ : i ∈ Finset.range (q + 1)) => gaussianCoeff_nonneg a hM q i)
      (show n ∈ Finset.range (q + 1) by simp; omega)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hnC (Real.rpow_nonneg (htime x hx).le _)) (Real.exp_pos _).le

end HeatParametrix
