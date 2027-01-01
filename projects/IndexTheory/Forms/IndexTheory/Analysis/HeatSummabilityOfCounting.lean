import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! # Positive-time spectral summability from polynomial counting bounds -/
noncomputable section
open scoped BigOperators

namespace Real
private theorem summable_shifted_polynomial_exp (p : ℕ) {t : ℝ} (ht : 0 < t) (K : ℝ) :
    Summable (fun n : ℕ => K * ((n : ℝ) + 2) ^ p * Real.exp (-t * n)) := by
  let r := Real.exp (-t)
  have hrpos : 0 < r := Real.exp_pos _
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hrpos]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  have hs := ((summable_pow_mul_geometric_of_norm_lt_one p hr).comp_injective
    (add_left_injective 2)).mul_left (K / r ^ 2)
  apply hs.congr
  intro n
  have he : Real.exp (-t * (n : ℝ)) = r ^ n := by
    rw [mul_comm, Real.exp_nat_mul]
  rw [he]
  dsimp only [Function.comp_apply]
  push_cast
  rw [pow_add]
  field_simp [ne_of_gt hrpos]

/-- Nonnegative spectral rates with finite sublevel sets and a polynomial
counting bound have an absolutely summable heat weight at every positive time. -/
theorem summable_exp_neg_mul_of_polynomial_count {ι : Type*}
    (rate : ι → ℝ) (hrate : ∀ i, 0 ≤ rate i)
    (hfinite : ∀ L : ℝ, {i | rate i ≤ L}.Finite)
    (K : ℝ) (p : ℕ)
    (hcount : ∀ L : ℝ, 0 ≤ L →
      (Nat.card {i | rate i ≤ L} : ℝ) ≤ K * (L + 1) ^ p)
    {t : ℝ} (ht : 0 < t) : Summable (fun i => Real.exp (-t * rate i)) := by
  classical
  let s : ℕ → Set ι := fun n => {i | ⌊rate i⌋₊ = n}
  have hsub (n : ℕ) : s n ⊆ {i | rate i ≤ (n : ℝ) + 1} := by
    intro i hi
    have hb := Nat.lt_floor_add_one (rate i)
    change ⌊rate i⌋₊ = n at hi
    rw [hi] at hb
    exact hb.le
  have hfin (n : ℕ) : (s n).Finite := (hfinite _).subset (hsub n)
  have hpart : ∀ i : ι, ∃! n : ℕ, i ∈ s n := by
    intro i
    exact ⟨⌊rate i⌋₊, rfl, fun _ h => h.symm⟩
  apply (summable_partition (fun i => (Real.exp_pos (-t * rate i)).le) hpart).mpr
  refine ⟨fun n => ?_, ?_⟩
  · let : Fintype (s n) := (hfin n).fintype
    exact (hasSum_fintype _).summable
  apply Summable.of_nonneg_of_le
    (fun n => tsum_nonneg (fun _ => (Real.exp_pos _).le)) _
    (summable_shifted_polynomial_exp p ht K)
  intro n
  let : Fintype (s n) := (hfin n).fintype
  have hcard : Nat.card (s n) ≤ Nat.card {i | rate i ≤ (n : ℝ) + 1} := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard (hsub n) (hfinite _)
  have hcardR : (Nat.card (s n) : ℝ) ≤ K * ((n : ℝ) + 2) ^ p := by
    have h := (show (Nat.card (s n) : ℝ) ≤
      (Nat.card {i | rate i ≤ (n : ℝ) + 1} : ℝ) by exact_mod_cast hcard).trans
        (hcount ((n : ℝ) + 1) (by positivity))
    convert h using 1
    ring
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _i : s n, Real.exp (-t * (n : ℝ)) := by
      apply Finset.sum_le_sum
      intro i _
      apply Real.exp_le_exp.mpr
      have hf := Nat.floor_le (hrate i)
      have hi : ⌊rate (i : ι)⌋₊ = n := i.property
      rw [hi] at hf
      exact mul_le_mul_of_nonpos_left hf (neg_nonpos.mpr ht.le)
    _ = (Nat.card (s n) : ℝ) * Real.exp (-t * (n : ℝ)) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcardR (Real.exp_pos _).le

end Real
