/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Normed.Operator.Prod

/-! # Gaussian tensor jets at normalized positive time -/

set_option autoImplicit false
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

private def normalizedProductCoeff (a M : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
    |(descPochhammer ℝ i).eval a| * M

private theorem normalizedProductCoeff_nonneg (a : ℝ) {M : ℝ} (hM : 0 ≤ M) (n : ℕ) :
    0 ≤ normalizedProductCoeff a M n := by
  apply Finset.sum_nonneg
  intro i _
  positivity

private theorem normalized_time_product_bound {U : Set (E × ℝ)} (hU : IsOpen U)
    {A : E × ℝ → ℝ} {q n : ℕ} (hA : ContDiffOn ℝ q A U) (hn : n ≤ q)
    (htime : ∀ z ∈ U, 0 < z.2) {x : E × ℝ} (hx : x ∈ U) (hx1 : x.2 = 1)
    (a : ℝ) {M : ℝ}
    (hjets : ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i A x‖ ≤ M) :
    ‖iteratedFDeriv ℝ n (fun z => z.2 ^ a * A z) x‖ ≤ normalizedProductCoeff a M n := by
  have hp : ContDiffOn ℝ q (fun z : E × ℝ => z.2 ^ a) U :=
    contDiffOn_snd.rpow_const_of_ne (fun z hz => (htime z hz).ne')
  apply (norm_mul_jet hU hp hA hn hx).trans
  apply Finset.sum_le_sum
  intro i hi
  have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have ht := norm_time_rpow_jet a i (htime x hx)
  rw [hx1, Real.one_rpow, mul_one] at ht
  exact mul_le_mul (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
    (hjets (n - i) (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)

private def normalizedPhaseScale (M : ℝ) (q : ℕ) : ℝ :=
  1 + ∑ i ∈ Finset.range (q + 1), normalizedProductCoeff (-1) (max 1 M) i

private theorem normalizedPhaseScale_ge_one (M : ℝ) (q : ℕ) :
    1 ≤ normalizedPhaseScale M q := by
  apply le_add_of_nonneg_right
  exact Finset.sum_nonneg fun i _ => normalizedProductCoeff_nonneg _ (by positivity) i

private theorem normalized_phase_bound {U : Set (E × ℝ)} (hU : IsOpen U)
    {S : E × ℝ → ℝ} {q n : ℕ} (hS : ContDiffOn ℝ q S U) (hn : n ≤ q)
    (htime : ∀ z ∈ U, 0 < z.2) {x : E × ℝ} (hx : x ∈ U) (hx1 : x.2 = 1)
    (hS0 : 0 ≤ S x) (M : ℝ)
    (hjets : ∀ i, 1 ≤ i → i ≤ q → ‖iteratedFDeriv ℝ i S x‖ ≤ M * (1 + S x)) :
    ‖iteratedFDeriv ℝ n (fun z => -S z / z.2) x‖ ≤
      normalizedPhaseScale M q * (1 + S x) := by
  have hb : ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i S x‖ ≤ max 1 M * (1 + S x) := by
    intro i hi
    by_cases hi0 : i = 0
    · subst i
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg hS0]
      nlinarith [le_max_left (1 : ℝ) M]
    · exact (hjets i (Nat.one_le_iff_ne_zero.mpr hi0) (hi.trans hn)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hh := normalized_time_product_bound hU hS hn htime hx hx1 (-1)
    hb
  have he : (fun z : E × ℝ => -S z / z.2) =
      -(fun z => z.2 ^ (-1 : ℝ) * S z) := by
    funext z
    simp only [Pi.neg_apply, Real.rpow_neg_one, div_eq_mul_inv]
    ring
  rw [he, iteratedFDeriv_neg, Pi.neg_apply, norm_neg]
  apply hh.trans
  have hc : normalizedProductCoeff (-1) (max 1 M) n ≤ normalizedPhaseScale M q := by
    have h := Finset.single_le_sum (fun i (_ : i ∈ Finset.range (q + 1)) =>
      normalizedProductCoeff_nonneg (-1) (show 0 ≤ max 1 M by positivity) i)
      (show n ∈ Finset.range (q + 1) by simp; omega)
    unfold normalizedPhaseScale
    linarith
  have hp : normalizedProductCoeff (-1) (max 1 M * (1 + S x)) n =
      normalizedProductCoeff (-1) (max 1 M) n * (1 + S x) := by
    simp only [normalizedProductCoeff, Finset.sum_mul, mul_assoc]
  rw [hp]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

private theorem normalized_exp_bound {U : Set (E × ℝ)} (hU : IsOpen U)
    {S : E × ℝ → ℝ} {q n : ℕ} (hS : ContDiffOn ℝ q S U) (hn : n ≤ q)
    (htime : ∀ z ∈ U, 0 < z.2) {x : E × ℝ} (hx : x ∈ U) (hx1 : x.2 = 1)
    (hS0 : 0 ≤ S x) (M : ℝ)
    (hjets : ∀ i, 1 ≤ i → i ≤ q → ‖iteratedFDeriv ℝ i S x‖ ≤ M * (1 + S x)) :
    ‖iteratedFDeriv ℝ n (fun z => Real.exp (-S z / z.2)) x‖ ≤
      n.factorial * normalizedPhaseScale M q ^ n * (1 + S x) ^ n * Real.exp (-S x) := by
  have hD : 1 ≤ normalizedPhaseScale M q * (1 + S x) := by
    nlinarith [normalizedPhaseScale_ge_one M q]
  have hp : ContDiffOn ℝ n (fun z => -S z / z.2) U :=
    (hS.neg.div contDiffOn_snd (fun z hz => (htime z hz).ne')).of_le (by exact_mod_cast hn)
  have hh := norm_exp_comp_jet _ U hU n hp hx (normalizedPhaseScale M q * (1 + S x))
    (fun i hi hin => (normalized_phase_bound hU hS (hin.trans hn) htime hx hx1 hS0 M hjets).trans
      (le_self_pow₀ hD (by omega)))
  convert hh using 1
  rw [hx1, div_one, mul_pow]
  ring

/-- Bounded normalized amplitude jets and phase jets growing at most linearly
in the phase give a full tensor Gaussian bound at normalized time one. The
constant is chosen before the functions, domain and evaluation point. -/
theorem exists_normalized_gaussian_jet_bound (a M : ℝ) (hM : 0 ≤ M) (q : ℕ) :
    ∃ C > 0, ∀ (U : Set (E × ℝ)), IsOpen U → ∀ (S A : E × ℝ → ℝ),
      ContDiffOn ℝ q S U → ContDiffOn ℝ q A U →
      (∀ z ∈ U, 0 < z.2) → ∀ x ∈ U, x.2 = 1 → 0 ≤ S x →
      (∀ i, 1 ≤ i → i ≤ q → ‖iteratedFDeriv ℝ i S x‖ ≤ M * (1 + S x)) →
      (∀ i, i ≤ q → ‖iteratedFDeriv ℝ i A x‖ ≤ M) →
      ‖iteratedFDeriv ℝ q (fun z => z.2 ^ a * Real.exp (-S z / z.2) * A z) x‖ ≤
        C * Real.exp (-S x / 2) := by
  let C := ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * normalizedProductCoeff a M i *
    ((q - i).factorial * normalizedPhaseScale M q ^ (q - i))
  have hscale : 0 ≤ normalizedPhaseScale M q :=
    (normalizedPhaseScale_ge_one M q).trans' (by norm_num)
  have hC : 0 ≤ C := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (normalizedProductCoeff_nonneg a hM i)) (by positivity)
  let D := (2 : ℝ) ^ q * q.factorial * Real.exp (1 / 2)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨1 + C * D, by positivity, ?_⟩
  intro U hU S A hS hA htime x hx hx1 hS0 hSj hAj
  have hp : ContDiffOn ℝ q (fun z : E × ℝ => z.2 ^ a * A z) U :=
    (contDiffOn_snd.rpow_const_of_ne (fun z hz => (htime z hz).ne')).mul hA
  have hg : ContDiffOn ℝ q (fun z => Real.exp (-S z / z.2)) U :=
    (hS.neg.div contDiffOn_snd (fun z hz => (htime z hz).ne')).exp
  have he : (fun z : E × ℝ => z.2 ^ a * Real.exp (-S z / z.2) * A z) =
      (fun z => (z.2 ^ a * A z) * Real.exp (-S z / z.2)) := by funext z; ring
  rw [he]
  apply (norm_mul_jet hU hp hg le_rfl hx).trans
  have hb : (∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) *
      ‖iteratedFDeriv ℝ i (fun z : E × ℝ => z.2 ^ a * A z) x‖ *
      ‖iteratedFDeriv ℝ (q - i) (fun z => Real.exp (-S z / z.2)) x‖) ≤
      C * ((1 + S x) ^ q * Real.exp (-S x)) := by
    dsimp only [C]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hin : i ≤ q := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hpa := normalized_time_product_bound hU hA hin htime hx hx1 a
      (fun j hj => hAj j (hj.trans hin))
    have hpg := normalized_exp_bound hU hS (Nat.sub_le q i) htime hx hx1 hS0 M hSj
    have hcoeff : 0 ≤ normalizedProductCoeff a M i := normalizedProductCoeff_nonneg a hM i
    have hpow : (1 + S x) ^ (q - i) ≤ (1 + S x) ^ q :=
      pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)
    calc
      _ ≤ (q.choose i : ℝ) * normalizedProductCoeff a M i *
          ((q - i).factorial * normalizedPhaseScale M q ^ (q - i) *
            (1 + S x) ^ (q - i) * Real.exp (-S x)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpa (Nat.cast_nonneg _)) hpg
          (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (normalizedProductCoeff_nonneg a hM i))
      _ ≤ (q.choose i : ℝ) * normalizedProductCoeff a M i *
          ((q - i).factorial * normalizedPhaseScale M q ^ (q - i) *
            (1 + S x) ^ q * Real.exp (-S x)) := by
        gcongr
      _ = _ := by ring
  apply hb.trans
  have hab := polynomial_gaussian_absorption hS0 q
  change (1 + S x) ^ q * Real.exp (-S x) ≤ D * Real.exp (-S x / 2) at hab
  have hh := mul_le_mul_of_nonneg_left hab hC
  nlinarith [Real.exp_pos (-S x / 2)]

end HeatParametrix
