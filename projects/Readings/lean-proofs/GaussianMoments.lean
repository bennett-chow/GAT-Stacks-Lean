/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! # Second and fourth moments of the Gaussian

Source: Mean Curvature Flow, smooth flows, *Second and fourth moments of the Gaussian*
(`smooth-density/moments`).

Let `Y` have density `ρ(y) = (4π)^{-m/2} e^{-|y|²/4}` on `ℝᵐ = EuclideanSpace ℝ (Fin m)`, and
write `E` for integration against `ρ dy`, with `dy` Lebesgue measure. Writing `Y = √2 Z`, the
coordinates of `Z` are independent standard normals, so each coordinate of `Y` has variance `2`.
This factor `2` is what makes `2m - |Y|²` average to zero. We prove

* mass one: `E[1] = 1`, and `E[Yᵢ] = 0`;
* `E[YᵢYⱼ] = 2δᵢⱼ`;
* `E[YᵢYⱼYₖYₗ] = 4(δᵢⱼδₖₗ + δᵢₖδⱼₗ + δᵢₗδⱼₖ)`; in particular `E[Yᵢ⁴] = 12` and
  `E[Yᵢ²Yⱼ²] = 4` for `i ≠ j`;
* `E[2m - |Y|²] = 0`;
* for a bilinear map `B : ℝᵐ × ℝᵐ → N` into a real inner product space, with
  `|B|² = Σᵢⱼ |B(eᵢ, eⱼ)|²`: `E[½ Σₗ |B(Y, eₗ)|²] = |B|²`;
* if moreover `B` is symmetric, `H = Σᵢ B(eᵢ, eᵢ)` and `V ∈ N`, then
  `E|B(Y,Y)/2 - V|² = 2|B|² + |H - V|²`.

The proof is by coordinates. The density factors as `∏ₙ g(yₙ)` with
`g(x) = (4π)^{-1/2} e^{-x²/4}`, so by Fubini a monomial `∏ yₙ^{cₙ}` integrates to the product of
the one-dimensional moments `∫ x^c g`. These are `1, 0, 2, 0, 12` for `c = 0, …, 4`: odd moments
vanish by symmetry and even ones come from the Gamma integral. The fourth-moment formula is a
check over the fifteen patterns of coincidences among `i, j, k, l`. The bilinear identities expand
`B(Y, ·)` and `B(Y, Y)` in the standard basis and contract with these moments; the symmetry of `B`
is used once, to identify `⟨B(eᵢ,eⱼ), B(eⱼ,eᵢ)⟩` with `|B(eᵢ,eⱼ)|²`. No diagonalization is used.
-/

namespace RicciFlow.MeanCurvatureFlow.GaussianMoments

open MeasureTheory Real

/-- The one-dimensional factor `(4π)^{-1/2} e^{-x²/4}`: the density of a centred normal law
of variance `2`. -/
private noncomputable def g1 (x : ℝ) : ℝ := (4 * π) ^ (-(1 : ℝ) / 2) * exp (-x ^ 2 / 4)

private lemma c_eq : (4 * π) ^ (-(1 : ℝ) / 2) = (2 * √π)⁻¹ := by
  rw [neg_div, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma integrable_pow_mul_g1 (k : ℕ) : Integrable (fun x : ℝ => x ^ k * g1 x) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 4) (by norm_num)
    (s := (k : ℝ)) (by have := k.cast_nonneg (α := ℝ); linarith)
  refine (h.const_mul ((4 * π) ^ (-(1 : ℝ) / 2))).congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [g1, Real.rpow_natCast]
  ring_nf

private lemma g1_moment_odd {k : ℕ} (hk : Odd k) : ∫ x, x ^ k * g1 x = 0 := by
  have h := integral_neg_eq_self (fun x : ℝ => x ^ k * g1 x) volume
  have h2 : (fun x : ℝ => (-x) ^ k * g1 (-x)) = fun x => -(x ^ k * g1 x) := by
    ext x; simp [g1, hk.neg_pow]
  rw [h2, integral_neg] at h
  linarith

private lemma g1_moment_even (n : ℕ) : ∫ x, x ^ (2 * n) * g1 x =
    (2 * √π)⁻¹ * (2 * ((1 / 4 : ℝ) ^ (-((2 * n : ℝ) + 1) / 2) * (1 / 2) *
      Gamma (((2 * n : ℝ) + 1) / 2))) := by
  have h := integral_comp_abs (f := fun t : ℝ => (4 * π) ^ (-(1 : ℝ) / 2) *
    (t ^ ((2 * n : ℕ) : ℝ) * exp (-(1 / 4) * t ^ (2 : ℝ))))
  have hl : (fun x : ℝ => x ^ (2 * n) * g1 x) = fun x => (4 * π) ^ (-(1 : ℝ) / 2) *
      (|x| ^ ((2 * n : ℕ) : ℝ) * exp (-(1 / 4) * |x| ^ (2 : ℝ))) := by
    ext x
    rw [Real.rpow_natCast, Real.rpow_two, sq_abs, (even_two_mul n).pow_abs, g1]
    ring_nf
  have hq : (-1 : ℝ) < ((2 * n : ℕ) : ℝ) := by
    have := (2 * n).cast_nonneg (α := ℝ); linarith
  rw [hl, h, integral_const_mul, integral_rpow_mul_exp_neg_mul_rpow (by norm_num) hq
    (by norm_num), c_eq]
  push_cast
  ring

private lemma quarter_rpow (n : ℕ) :
    (1 / 4 : ℝ) ^ (-((2 * n : ℝ) + 1) / 2) = 2 * 4 ^ n := by
  rw [show (1 / 4 : ℝ) = 2 ^ (-2 : ℝ) by rw [Real.rpow_neg (by norm_num)]; norm_num,
    ← Real.rpow_mul (by norm_num),
    show (-2 : ℝ) * (-((2 * n : ℝ) + 1) / 2) = ((2 * n + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, pow_succ, pow_mul]
  norm_num
  ring

private lemma gamma_three_halves : Gamma (3 / 2) = √π / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  ring

private lemma gamma_five_halves : Gamma (5 / 2) = 3 * √π / 4 := by
  rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_three_halves]
  ring

private lemma g1_moment_zero : ∫ x, x ^ 0 * g1 x = 1 := by
  have h := g1_moment_even 0
  have hq := quarter_rpow 0
  simp only [mul_zero, Nat.cast_zero] at h hq
  rw [h, hq, zero_add, Real.Gamma_one_half_eq]
  have : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  field_simp

private lemma g1_moment_two : ∫ x, x ^ 2 * g1 x = 2 := by
  have h := g1_moment_even 1
  have hq := quarter_rpow 1
  simp only [mul_one, Nat.cast_one] at h hq
  rw [h, hq, show (2 : ℝ) + 1 = 3 by norm_num, gamma_three_halves]
  have : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  field_simp
  norm_num

private lemma g1_moment_four : ∫ x, x ^ 4 * g1 x = 12 := by
  have h := g1_moment_even 2
  have hq := quarter_rpow 2
  simp only [Nat.cast_ofNat] at h hq
  rw [show 2 * 2 = 4 by norm_num] at h
  rw [h, hq, show (2 * 2 : ℝ) + 1 = 5 by norm_num, gamma_five_halves]
  have : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  field_simp
  norm_num

/-- The Gaussian density `(4π)^{-m/2} e^{-|y|²/4}` on `ℝᵐ`, with Lebesgue measure. Each
coordinate has variance `2`, not `1`. The headline theorems below write this expression out. -/
noncomputable def density (m : ℕ) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (4 * π) ^ (-(m : ℝ) / 2) * exp (-‖y‖ ^ 2 / 4)

variable {m : ℕ}

/-- The density is the product of the one-dimensional factors in the coordinates. -/
private lemma density_eq_prod (y : EuclideanSpace ℝ (Fin m)) :
    density m y = ∏ n, g1 (y n) := by
  simp only [density, g1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [show -(m : ℝ) / 2 = (-(1 : ℝ) / 2) * m by ring, Real.rpow_mul_natCast (by positivity),
    ← Real.exp_sum, EuclideanSpace.real_norm_sq_eq]
  congr 2
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  simp [neg_div]

/-- Fubini: a monomial `∏ yₙ^{cₙ}` integrates to the product of one-dimensional moments. -/
private lemma integral_monomial (c : Fin m → ℕ) :
    ∫ y : EuclideanSpace ℝ (Fin m), (∏ n, y n ^ c n) * density m y =
      ∏ n, ∫ x, x ^ c n * g1 x := by
  rw [← (PiLp.volume_preserving_toLp (Fin m)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  simp_rw [density_eq_prod, ← Finset.prod_mul_distrib]
  exact integral_fintype_prod_volume_eq_prod (fun n x => x ^ c n * g1 x)

private lemma integrable_monomial (c : Fin m → ℕ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin m) => (∏ n, y n ^ c n) * density m y) := by
  rw [← (PiLp.volume_preserving_toLp (Fin m)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  simp only [Function.comp_def, density_eq_prod, ← Finset.prod_mul_distrib]
  exact Integrable.fintype_prod (f := fun n x => x ^ c n * g1 x) (μ := fun _ => volume)
    fun n => integrable_pow_mul_g1 _

private lemma prod_single (y : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    ∏ n, y n ^ (if n = i then 1 else 0) = y i := by
  rw [Finset.prod_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
  simp

private lemma prod_pow_add (y : EuclideanSpace ℝ (Fin m)) (a b : Fin m → ℕ) :
    ∏ n, y n ^ (a n + b n) = (∏ n, y n ^ a n) * ∏ n, y n ^ b n := by
  simp [pow_add, Finset.prod_mul_distrib]

private lemma quartic_eq (y : EuclideanSpace ℝ (Fin m)) (i j k l : Fin m) :
    y i * y j * y k * y l = ∏ n, y n ^ ((if n = i then 1 else 0) + (if n = j then 1 else 0) +
      (if n = k then 1 else 0) + (if n = l then 1 else 0)) := by
  rw [prod_pow_add, prod_pow_add, prod_pow_add, prod_single, prod_single, prod_single,
    prod_single]

private lemma quadratic_eq (y : EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    y i * y j = ∏ n, y n ^ ((if n = i then 1 else 0) + (if n = j then 1 else 0)) := by
  rw [prod_pow_add, prod_single, prod_single]

private lemma integrable_quartic (i j k l : Fin m) :
    Integrable (fun y : EuclideanSpace ℝ (Fin m) => y i * y j * y k * y l * density m y) := by
  simp_rw [quartic_eq]
  exact integrable_monomial _

private lemma integrable_quadratic (i j : Fin m) :
    Integrable (fun y : EuclideanSpace ℝ (Fin m) => y i * y j * density m y) := by
  simp_rw [quadratic_eq]
  exact integrable_monomial _

private lemma integrable_density : Integrable (density m) := by
  simpa using integrable_monomial (m := m) 0

private lemma prod_count4 (M : ℕ → ℝ) (h0 : M 0 = 1) (h1 : M 1 = 0) (h2 : M 2 = 2)
    (h3 : M 3 = 0) (h4 : M 4 = 12) (i j k l : Fin m) :
    ∏ n, M ((if n = i then 1 else 0) + (if n = j then 1 else 0) + (if n = k then 1 else 0) +
      (if n = l then 1 else 0)) =
      4 * ((if i = j ∧ k = l then 1 else 0) + (if i = k ∧ j = l then 1 else 0) +
        (if i = l ∧ j = k then 1 else 0)) := by
  rw [← Finset.prod_subset (Finset.subset_univ {i, j, k, l})]
  · by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hil : i = l <;>
      by_cases hjk : j = k <;> by_cases hjl : j = l <;> by_cases hkl : k = l <;>
      simp_all [Finset.prod_insert, eq_comm] <;> norm_num
  · intro n _ hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [hn.1, hn.2.1, hn.2.2.1, hn.2.2.2, h0]

private lemma prod_count2 (M : ℕ → ℝ) (h0 : M 0 = 1) (h1 : M 1 = 0) (h2 : M 2 = 2)
    (i j : Fin m) :
    ∏ n, M ((if n = i then 1 else 0) + (if n = j then 1 else 0)) = if i = j then 2 else 0 := by
  rw [← Finset.prod_subset (Finset.subset_univ {i, j})]
  · by_cases hij : i = j <;> simp_all [Finset.prod_insert, eq_comm]
  · intro n _ hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [hn.1, hn.2, h0]

private lemma m_one : ∫ x, x ^ 1 * g1 x = 0 := g1_moment_odd odd_one

private lemma m_three : ∫ x, x ^ 3 * g1 x = 0 := g1_moment_odd (by decide)

private lemma mass_rho : ∫ y : EuclideanSpace ℝ (Fin m), density m y = 1 := by
  have h := integral_monomial (m := m) 0
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul] at h
  have h0 : ∫ x, g1 x = 1 := by simpa using g1_moment_zero
  rw [h]
  simp [h0]

private lemma first_rho (i : Fin m) :
    ∫ y : EuclideanSpace ℝ (Fin m), y i * density m y = 0 := by
  simp_rw [← prod_single _ i, integral_monomial]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using m_one)

private lemma second_rho (i j : Fin m) :
    ∫ y : EuclideanSpace ℝ (Fin m), y i * y j * density m y = if i = j then 2 else 0 := by
  simp_rw [quadratic_eq, integral_monomial]
  exact prod_count2 (fun k => ∫ x, x ^ k * g1 x) g1_moment_zero m_one g1_moment_two i j

private lemma fourth_rho (i j k l : Fin m) :
    ∫ y : EuclideanSpace ℝ (Fin m), y i * y j * y k * y l * density m y =
      4 * ((if i = j ∧ k = l then 1 else 0) + (if i = k ∧ j = l then 1 else 0) +
        (if i = l ∧ j = k then 1 else 0)) := by
  simp_rw [quartic_eq, integral_monomial]
  exact prod_count4 (fun k => ∫ x, x ^ k * g1 x) g1_moment_zero m_one g1_moment_two m_three
    g1_moment_four i j k l

private lemma quadratic_form_mul (a : Fin m → Fin m → ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    (∑ i, ∑ j, a i j * (y i * y j)) * density m y =
      ∑ i, ∑ j, a i j * (y i * y j * density m y) := by
  simp only [Finset.sum_mul, mul_assoc]

private lemma quartic_form_mul (a : Fin m → Fin m → Fin m → Fin m → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    (∑ i, ∑ j, ∑ k, ∑ l, a i j k l * (y i * y j * y k * y l)) * density m y =
      ∑ i, ∑ j, ∑ k, ∑ l, a i j k l * (y i * y j * y k * y l * density m y) := by
  simp only [Finset.sum_mul, mul_assoc]

/-- A quadratic form `Σᵢⱼ aᵢⱼ yᵢ yⱼ` times the Gaussian density is Lebesgue integrable. -/
theorem integrable_quadratic_form (a : Fin m → Fin m → ℝ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin m) =>
      (∑ i, ∑ j, a i j * (y i * y j)) * density m y) := by
  simp_rw [quadratic_form_mul]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_quadratic i j).const_mul _

/-- A quartic form `Σ aᵢⱼₖₗ yᵢ yⱼ yₖ yₗ` times the Gaussian density is Lebesgue integrable. -/
theorem integrable_quartic_form (a : Fin m → Fin m → Fin m → Fin m → ℝ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin m) =>
      (∑ i, ∑ j, ∑ k, ∑ l, a i j k l * (y i * y j * y k * y l)) * density m y) := by
  simp_rw [quartic_form_mul]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
    (integrable_quartic i j k l).const_mul _

/-- Gaussian average of a quadratic form: since `E[YᵢYⱼ] = 2δᵢⱼ`, it is twice the trace,
`E[Σᵢⱼ aᵢⱼ YᵢYⱼ] = 2 Σᵢ aᵢᵢ`. No symmetry of `a` is needed. -/
theorem integral_quadratic_form (a : Fin m → Fin m → ℝ) :
    ∫ y : EuclideanSpace ℝ (Fin m), (∑ i, ∑ j, a i j * (y i * y j)) * density m y =
      2 * ∑ i, a i i := by
  simp_rw [quadratic_form_mul]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_quadratic i j).const_mul _]
  simp_rw [integral_finsetSum _ fun j _ => (integrable_quadratic _ j).const_mul _,
    integral_const_mul, second_rho]
  simp [Finset.mul_sum, mul_comm]

private lemma tA (a : Fin m → Fin m → Fin m → Fin m → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, a i j k l * (if i = j ∧ k = l then 1 else 0) =
      ∑ i, ∑ k, a i i k k := by
  simp [ite_and, Finset.sum_ite_irrel]

private lemma tB (a : Fin m → Fin m → Fin m → Fin m → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, a i j k l * (if i = k ∧ j = l then 1 else 0) =
      ∑ i, ∑ j, a i j i j := by
  simp [ite_and, Finset.sum_ite_irrel]

private lemma tC (a : Fin m → Fin m → Fin m → Fin m → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, a i j k l * (if i = l ∧ j = k then 1 else 0) =
      ∑ i, ∑ j, a i j j i := by
  simp [ite_and]

/-- Gaussian average of a quartic form, from `E[YᵢYⱼYₖYₗ] = 4(δᵢⱼδₖₗ + δᵢₖδⱼₗ + δᵢₗδⱼₖ)`:
`E[Σ aᵢⱼₖₗ YᵢYⱼYₖYₗ] = 4(Σᵢₖ aᵢᵢₖₖ + Σᵢⱼ aᵢⱼᵢⱼ + Σᵢⱼ aᵢⱼⱼᵢ)`. No symmetry of `a` is needed. -/
theorem integral_quartic_form (a : Fin m → Fin m → Fin m → Fin m → ℝ) :
    ∫ y : EuclideanSpace ℝ (Fin m),
        (∑ i, ∑ j, ∑ k, ∑ l, a i j k l * (y i * y j * y k * y l)) * density m y =
      4 * (∑ i, ∑ k, a i i k k + ∑ i, ∑ j, a i j i j + ∑ i, ∑ j, a i j j i) := by
  simp_rw [quartic_form_mul]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
    (integrable_quartic i j k l).const_mul _]
  simp_rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun l _ => (integrable_quartic _ j k l).const_mul _,
    integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
    (integrable_quartic _ _ k l).const_mul _,
    integral_finsetSum _ fun l _ => (integrable_quartic _ _ _ l).const_mul _,
    integral_const_mul, fourth_rho]
  have e : ∀ x A B C : ℝ,
      x * (4 * (A + B + C)) = 4 * (x * A) + 4 * (x * B) + 4 * (x * C) := by
    intros; ring
  simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, tA, tB, tC]
  ring

private lemma trace_rho :
    ∫ y : EuclideanSpace ℝ (Fin m), (2 * m - ‖y‖ ^ 2) * density m y = 0 := by
  have hn : ∀ y : EuclideanSpace ℝ (Fin m),
      ‖y‖ ^ 2 = ∑ i, ∑ j, (if i = j then 1 else 0) * (y i * y j) := by
    intro y
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [sq]
  have hf : (fun y : EuclideanSpace ℝ (Fin m) => (2 * m - ‖y‖ ^ 2) * density m y) = fun y =>
      2 * m * density m y -
        (∑ i, ∑ j, (if i = j then 1 else 0) * (y i * y j)) * density m y := by
    funext y; rw [hn]; ring
  rw [hf, integral_sub (integrable_density.const_mul _) (integrable_quadratic_form _),
    integral_const_mul, mass_rho, integral_quadratic_form]
  simp

private lemma expand (y : EuclideanSpace ℝ (Fin m)) :
    y = ∑ i, y i • EuclideanSpace.single i (1 : ℝ) := by
  ext n
  simp [Pi.single_apply]

variable {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℝ N]

private lemma B_left
    (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) →ₗ[ℝ] N)
    (y w : EuclideanSpace ℝ (Fin m)) :
    B y w = ∑ i, y i • B (EuclideanSpace.single i 1) w := by
  conv_lhs => rw [expand y]
  simp

private lemma B_right
    (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) →ₗ[ℝ] N)
    (x y : EuclideanSpace ℝ (Fin m)) :
    B x y = ∑ j, y j • B x (EuclideanSpace.single j 1) := by
  conv_lhs => rw [expand y]
  simp

private lemma B_diag
    (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) →ₗ[ℝ] N)
    (y : EuclideanSpace ℝ (Fin m)) :
    B y y = ∑ i, ∑ j,
      (y i * y j) • B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [B_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [B_right, Finset.smul_sum]
  simp [smul_smul]

private lemma norm_sq_sum (b : Fin m → N) (y : EuclideanSpace ℝ (Fin m)) :
    ‖∑ i, y i • b i‖ ^ 2 = ∑ i, ∑ j, inner ℝ (b i) (b j) * (y i * y j) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma slice_rho
    (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) →ₗ[ℝ] N) :
    ∫ y : EuclideanSpace ℝ (Fin m),
      (1 / 2 * ∑ l : Fin m, ‖B y (EuclideanSpace.single l 1)‖ ^ 2) * density m y =
      ∑ i : Fin m, ∑ j : Fin m,
        ‖B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ^ 2 := by
  set b : Fin m → Fin m → N := fun i l => B (EuclideanSpace.single i 1)
    (EuclideanSpace.single l 1) with hb
  have hp : ∀ y : EuclideanSpace ℝ (Fin m),
      1 / 2 * ∑ l : Fin m, ‖B y (EuclideanSpace.single l 1)‖ ^ 2 =
        ∑ i, ∑ j, (1 / 2 * ∑ l, inner ℝ (b i l) (b j l)) * (y i * y j) := by
    intro y
    simp_rw [B_left B y, norm_sq_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  simp_rw [hp]
  rw [integral_quadratic_form, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
  simp [hb]

private lemma quadratic_rho
    (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) →ₗ[ℝ] N)
    (hB : ∀ x y, B x y = B y x) (V : N) :
    ∫ y : EuclideanSpace ℝ (Fin m), ‖(1 / 2 : ℝ) • B y y - V‖ ^ 2 * density m y =
      2 * ∑ i : Fin m, ∑ j : Fin m,
          ‖B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ^ 2 +
        ‖∑ i : Fin m, B (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) - V‖ ^ 2 := by
  set b : Fin m → Fin m → N := fun i j => B (EuclideanSpace.single i 1)
    (EuclideanSpace.single j 1) with hb
  have hw : ∀ y : EuclideanSpace ℝ (Fin m), ‖B y y‖ ^ 2 =
      ∑ i, ∑ j, ∑ k, ∑ l, inner ℝ (b i j) (b k l) * (y i * y j * y k * y l) := by
    intro y
    rw [B_diag, ← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hv : ∀ y : EuclideanSpace ℝ (Fin m), inner ℝ (B y y) V =
      ∑ i, ∑ j, inner ℝ (b i j) V * (y i * y j) := by
    intro y
    rw [B_diag, sum_inner]
    simp_rw [sum_inner, real_inner_smul_left]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hp : ∀ y : EuclideanSpace ℝ (Fin m),
      ‖(1 / 2 : ℝ) • B y y - V‖ ^ 2 * density m y =
      (∑ i, ∑ j, ∑ k, ∑ l, (1 / 4 * inner ℝ (b i j) (b k l)) * (y i * y j * y k * y l)) *
          density m y -
        (∑ i, ∑ j, inner ℝ (b i j) V * (y i * y j)) * density m y +
        ‖V‖ ^ 2 * density m y := by
    intro y
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, mul_pow, hw, hv]
    simp_rw [mul_assoc (1 / 4 : ℝ), ← Finset.mul_sum]
    norm_num
    ring
  simp_rw [hp]
  have i4 := integrable_quartic_form (m := m) fun i j k l => 1 / 4 * inner ℝ (b i j) (b k l)
  have i2 := integrable_quadratic_form (m := m) fun i j => inner ℝ (b i j) V
  rw [integral_add, integral_sub, integral_quartic_form, integral_quadratic_form,
    integral_const_mul, mass_rho]
  any_goals first
    | exact i4 | exact i2 | exact i4.sub i2 | exact integrable_density.const_mul _
  have hH : ‖∑ i, b i i - V‖ ^ 2 =
      ∑ i, ∑ k, inner ℝ (b i i) (b k k) - 2 * ∑ i, inner ℝ (b i i) V + ‖V‖ ^ 2 := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq (∑ i, b i i), sum_inner, sum_inner]
    simp_rw [inner_sum]
  have hs : ∀ i j, inner ℝ (b i j) (b j i) = ‖b i j‖ ^ 2 := by
    intro i j
    rw [hb]
    simp only
    rw [hB (EuclideanSpace.single j 1), real_inner_self_eq_norm_sq]
  simp only [hb] at hH hs ⊢
  rw [hH]
  simp_rw [← Finset.mul_sum, hs, real_inner_self_eq_norm_sq]
  ring

/-- **Mass one.** The Gaussian `(4π)^{-m/2} e^{-|y|²/4}` has total Lebesgue integral `1` on
`ℝᵐ`. The normalizing constant is `(4π)^{-m/2}` because each coordinate has variance `2`. -/
theorem gaussian_mass (m : ℕ) : ∫ y : EuclideanSpace ℝ (Fin m),
    (4 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 4) = 1 :=
  mass_rho

/-- **First moments vanish.** `E[Yᵢ] = 0` for the variance-`2` Gaussian on `ℝᵐ`, since the
density is even in each coordinate. -/
theorem gaussian_first_moment {m : ℕ} (i : Fin m) : ∫ y : EuclideanSpace ℝ (Fin m),
    y i * ((4 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 4)) = 0 :=
  first_rho i

/-- **Second moments.** `E[YᵢYⱼ] = 2δᵢⱼ`: the coordinates are uncorrelated and each has
variance `2` (not `1`). -/
theorem gaussian_second_moment {m : ℕ} (i j : Fin m) : ∫ y : EuclideanSpace ℝ (Fin m),
    y i * y j * ((4 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 4)) =
      if i = j then 2 else 0 :=
  second_rho i j

/-- **Fourth moments.** `E[YᵢYⱼYₖYₗ] = 4(δᵢⱼδₖₗ + δᵢₖδⱼₗ + δᵢₗδⱼₖ)` for the variance-`2`
Gaussian. When all four indices agree the three pairings all count, giving `E[Yᵢ⁴] = 12`; for two
distinct pairs exactly one pairing counts, giving `4`; otherwise some index occurs an odd number of
times and the moment vanishes. -/
theorem gaussian_fourth_moment {m : ℕ} (i j k l : Fin m) : ∫ y : EuclideanSpace ℝ (Fin m),
    y i * y j * y k * y l * ((4 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 4)) =
      4 * ((if i = j ∧ k = l then 1 else 0) + (if i = k ∧ j = l then 1 else 0) +
        (if i = l ∧ j = k then 1 else 0)) :=
  fourth_rho i j k l

/-- `E[Yᵢ⁴] = 12`: three times the squared variance `2² = 4`. -/
theorem gaussian_fourth_power {m : ℕ} (i : Fin m) : ∫ y : EuclideanSpace ℝ (Fin m),
    y i ^ 4 * ((4 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 4)) = 12 := by
  have h := gaussian_fourth_moment i i i i
  simp only [and_self, ite_true] at h
  norm_num at h
  refine Eq.trans ?_ h
  congr 1
  funext y
  ring

/-- `E[Yᵢ²Yⱼ²] = 4` for distinct indices `i ≠ j`, by independence of the coordinates: the
product of the two variances `2 · 2`. The hypothesis `i ≠ j` is used: for `i = j` the value
is `12`. -/
theorem gaussian_square_square {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    ∫ y : EuclideanSpace ℝ (Fin m),
      y i ^ 2 * y j ^ 2 * ((4 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 4)) = 4 := by
  have h := gaussian_fourth_moment i i j j
  simp only [and_self, ite_true, hij, ite_false] at h
  norm_num at h
  refine Eq.trans ?_ h
  congr 1
  funext y
  ring

/-- **Trace deficit.** `E[2m - |Y|²] = 0`: the mean of `|Y|²` is the trace `2m` of the
covariance `2·Id`. This is the cancellation that fails if the variance `2` is replaced by `1`. -/
theorem gaussian_trace_deficit (m : ℕ) : ∫ y : EuclideanSpace ℝ (Fin m),
    (2 * m - ‖y‖ ^ 2) * ((4 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 4)) = 0 :=
  trace_rho

/-- **Average of a slice.** For any bilinear map `B : ℝᵐ × ℝᵐ → N` into a real inner product
space, `E[½ Σₗ |B(Y, eₗ)|²] = Σᵢⱼ |B(eᵢ, eⱼ)|² = |B|²`, where `eₗ` is the standard basis.
Here `Σₗ |B(Y, eₗ)|²` is the squared Hilbert–Schmidt norm of `B(Y, ·)`. Only `E[YᵢYⱼ] = 2δᵢⱼ`
is used, and `B` need not be symmetric. -/
theorem gaussian_slice_average {m : ℕ} {N : Type*} [NormedAddCommGroup N]
    [InnerProductSpace ℝ N]
    (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) →ₗ[ℝ] N) :
    ∫ y : EuclideanSpace ℝ (Fin m),
      (1 / 2 * ∑ l : Fin m, ‖B y (EuclideanSpace.single l 1)‖ ^ 2) *
        ((4 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 4)) =
      ∑ i : Fin m, ∑ j : Fin m,
        ‖B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ^ 2 :=
  slice_rho B

/-- **Quadratic deficit.** For a symmetric bilinear map `B : ℝᵐ × ℝᵐ → N`, its trace
`H = Σᵢ B(eᵢ, eᵢ)` and any `V ∈ N`,
`E|B(Y,Y)/2 - V|² = 2|B|² + |H - V|²`, with `|B|² = Σᵢⱼ |B(eᵢ, eⱼ)|²`.
The mean of `B(Y,Y)/2 - V` is `H - V`, and its variance is `2|B|²`; the fourth moments supply the
latter. Symmetry `hB` is used to identify `⟨B(eᵢ,eⱼ), B(eⱼ,eᵢ)⟩ = |B(eᵢ,eⱼ)|²`; without it the
identity fails (take `B(e₁,e₂) = -B(e₂,e₁) ≠ 0`, other entries zero, so `B(Y,Y) = 0`). -/
theorem gaussian_quadratic_deficit {m : ℕ} {N : Type*} [NormedAddCommGroup N]
    [InnerProductSpace ℝ N]
    (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) →ₗ[ℝ] N)
    (hB : ∀ x y, B x y = B y x) (V : N) :
    ∫ y : EuclideanSpace ℝ (Fin m),
      ‖(1 / 2 : ℝ) • B y y - V‖ ^ 2 *
        ((4 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 4)) =
      2 * ∑ i : Fin m, ∑ j : Fin m,
          ‖B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ^ 2 +
        ‖∑ i : Fin m, B (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) - V‖ ^ 2 :=
  quadratic_rho B hB V

end RicciFlow.MeanCurvatureFlow.GaussianMoments
