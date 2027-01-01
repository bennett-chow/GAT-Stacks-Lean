/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sums of Rayleigh quotients and ordered eigenvalues

For a symmetric operator on a finite-dimensional real inner-product space, the
sum of its Rayleigh quotients on an orthonormal `k`-frame is at most the sum of its
largest `k` eigenvalues. The first `k` vectors of the ordered eigenbasis attain
this bound: `LinearMap.IsSymmetric.isGreatest_sum_inner`.

No positivity or spectral-gap hypothesis is required. The argument uses Parseval,
Bessel's inequality, and a finite scalar rearrangement inequality. This is the
spectral variational step in Chow--Jiang--Naber, `Chapter7.tex`,
`p:beta_second_moment`, manuscript snapshot `received-2026-10-23`.
-/

open scoped BigOperators RealInnerProductSpace

private lemma sum_mul_le_sum_of_separated {ι : Type*} [Fintype ι]
    (s : Finset ι) (a w : ι → ℝ) (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∀ i, w i ≤ 1)
    (hmass : ∑ i, w i = s.card)
    (hsep : ∀ i ∈ s, ∀ j ∉ s, a j ≤ a i) :
    ∑ i, a i * w i ≤ ∑ i ∈ s, a i := by
  classical
  obtain hs | hs := s.eq_empty_or_nonempty
  · subst s
    have hw : ∀ i, w i = 0 := by
      have hz : ∑ i, w i = 0 := by simpa using hmass
      exact fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hw₀ j)).mp hz i
        (Finset.mem_univ i)
    simp [hw]
  obtain ⟨j, hj, hmin⟩ := s.exists_min_image a hs
  have hterm (i : ι) : (a i - a j) * w i ≤ if i ∈ s then a i - a j else 0 := by
    by_cases hi : i ∈ s
    · simp only [ite_eq_left hi]
      nlinarith [hmin i hi, hw₁ i]
    · simp only [ite_eq_right hi]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hsep j hj i hi)) (hw₀ i)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hterm i)
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hmass] at hsum
  simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  linarith

private lemma card_fin_filter_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ i.val < k)).card = k := by
  obtain h | rfl := lt_or_eq_of_le hk
  · have hset : Finset.univ.filter (fun i : Fin n ↦ i.val < k) =
        Finset.Iio (⟨k, h⟩ : Fin n) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
    rw [hset, Fin.card_Iio]
  · simp

namespace LinearMap.IsSymmetric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
  {n : ℕ} (hn : Module.finrank ℝ E = n)

/-- A symmetric operator's quadratic form in its ordered orthonormal eigenbasis. -/
theorem inner_self_eq_sum_eigenvalues_mul_sq (x : E) :
    ⟪T x, x⟫ = ∑ i, hT.eigenvalues hn i * ⟪hT.eigenvectorBasis hn i, x⟫ ^ 2 := by
  rw [← (hT.eigenvectorBasis hn).sum_inner_mul_inner (T x) x]
  apply Finset.sum_congr rfl
  intro i _
  rw [hT x, hT.apply_eigenvectorBasis hn i, inner_smul_right, real_inner_comm x]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  ring

/-- The sum of Rayleigh quotients on an orthonormal family is bounded above by
 the sum of the same number of largest eigenvalues (Ky Fan's inequality). -/
theorem sum_inner_le_sum_eigenvalues {ι : Type*} [Fintype ι]
    {w : ι → E} (hw : Orthonormal ℝ w) :
    ∑ j, ⟪T (w j), w j⟫ ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < Fintype.card ι),
        hT.eigenvalues hn i := by
  classical
  let b := hT.eigenvectorBasis hn
  let a : Fin n → ℝ := fun i ↦ ∑ j, ⟪b i, w j⟫ ^ 2
  have hdim : Fintype.card ι ≤ n := by
    simpa only [hn] using hw.linearIndependent.fintype_card_le_finrank
  have ha₀ (i : Fin n) : 0 ≤ a i := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have ha₁ (i : Fin n) : a i ≤ 1 := by
    have h := hw.sum_inner_products_le (s := Finset.univ) (b i)
    simpa only [a, real_inner_comm, Real.norm_eq_abs, sq_abs, b.orthonormal.norm_eq_one,
      one_pow] using h
  have hmass : ∑ i, a i = (Fintype.card ι : ℝ) := by
    dsimp only [a]
    rw [Finset.sum_comm]
    simp only [b.sum_sq_inner_right, hw.norm_eq_one, one_pow, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
  have hs := sum_mul_le_sum_of_separated
    (Finset.univ.filter fun i : Fin n ↦ i.val < Fintype.card ι)
    (hT.eigenvalues hn) a ha₀ ha₁ (by rw [card_fin_filter_lt hdim]; exact hmass) ?_
  · convert hs using 1
    simp_rw [hT.inner_self_eq_sum_eigenvalues_mul_sq hn]
    rw [Finset.sum_comm]
    simp only [a, b, Finset.mul_sum]
  intro i hi j hj
  apply hT.eigenvalues_antitone hn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi hj
  exact Fin.le_iff_val_le_val.mpr (le_of_lt (lt_of_lt_of_le hi hj))

/-- The first `k` ordered eigenvectors realize the sum of the largest `k`
eigenvalues. This specifies an attaining frame without a spectral-gap assumption. -/
theorem sum_inner_eigenvectorBasis {k : ℕ} (hk : k ≤ n) :
    (∑ j : Fin k, ⟪T (hT.eigenvectorBasis hn (Fin.castLE hk j)),
      hT.eigenvectorBasis hn (Fin.castLE hk j)⟫) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), hT.eigenvalues hn i := by
  classical
  refine Finset.sum_bij (fun j _ ↦ Fin.castLE hk j) ?_ ?_ ?_ ?_
  · intro j _
    simp
  · intro i _ j _ hij
    exact Fin.castLE_injective hk hij
  · intro i hi
    have hi' : i.val < k := (Finset.mem_filter.mp hi).2
    exact ⟨⟨i.val, hi'⟩, Finset.mem_univ _, rfl⟩
  · intro j _
    simp only [hT.apply_eigenvectorBasis hn,
      real_inner_smul_left, RCLike.ofReal_real_eq_id, id_eq,
      real_inner_self_eq_norm_sq, (hT.eigenvectorBasis hn).orthonormal.norm_eq_one,
      one_pow, mul_one]

/-- The sum of the largest `k` eigenvalues is the attained maximum of the sum of
Rayleigh quotients on orthonormal `k`-frames (Ky Fan's variational principle). -/
theorem isGreatest_sum_inner (k : ℕ) (hk : k ≤ n) :
    IsGreatest {r : ℝ | ∃ w : Fin k → E, Orthonormal ℝ w ∧ ∑ j, ⟪T (w j), w j⟫ = r}
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), hT.eigenvalues hn i) := by
  classical
  constructor
  · let w : Fin k → E := hT.eigenvectorBasis hn ∘ Fin.castLE hk
    refine ⟨w, (hT.eigenvectorBasis hn).orthonormal.comp _ (Fin.castLE_injective hk), ?_⟩
    exact hT.sum_inner_eigenvectorBasis hn hk
  rintro r ⟨w, hw, rfl⟩
  simpa only [Fintype.card_fin] using hT.sum_inner_le_sum_eigenvalues hn hw

end LinearMap.IsSymmetric
