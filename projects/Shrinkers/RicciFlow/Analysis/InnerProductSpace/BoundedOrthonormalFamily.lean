/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.InnerProductSpace.OrthonormalCombinations

/-! # Quantitative orthonormal selection from a separated family

This proves Bamler III, `Lem_Eucl_vs_covering`, with explicit constants.
Only the finite spans used in the construction need finite dimension.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace InnerProductSpace

/-- Uniform coefficient bound for `m` orthonormal linear combinations.
Taking the maximum retains every coefficient already constructed. -/
def orthonormalCoefficientBound (A ℓ : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => max (orthonormalCoefficientBound A ℓ m)
      ((4 / ℓ) * (1 + m * A * orthonormalCoefficientBound A ℓ m))

theorem orthonormalCoefficientBound_nonneg (A ℓ : ℝ) (m : ℕ) :
    0 ≤ orthonormalCoefficientBound A ℓ m := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih.trans (le_max_left _ _)

theorem orthonormalCoefficientBound_mono (A ℓ : ℝ) :
    Monotone (orthonormalCoefficientBound A ℓ) :=
  monotone_nat_of_le_succ (fun _ => le_max_left _ _)

/-- The exact packing threshold produces `k+1` orthonormal combinations,
with coefficients bounded before the vector family or ambient space is
chosen. Neither the bound nor the threshold depends on the ambient dimension. -/
theorem exists_orthonormal_combinations_of_card_lt
    {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι]
    {v : ι → V} {A ℓ : ℝ} (k : ℕ)
    (hA : 0 < A) (hℓ : 0 < ℓ) (hv : ∀ i, ‖v i‖ ≤ A)
    (hsep : Pairwise (fun i j => ℓ ≤ dist (v i) (v j)))
    (hcard : Nat.ceil ((16 * A / ℓ + 1) ^ k) < Fintype.card ι) :
    ∃ a : Fin (k + 1) → ι → ℝ,
      Orthonormal ℝ (fun l => ∑ i, a l i • v i) ∧
      ∀ l i, |a l i| ≤ orthonormalCoefficientBound A ℓ (k + 1) := by
  classical
  have haux : ∀ m : ℕ,
      (∀ j < m, Nat.ceil ((16 * A / ℓ + 1) ^ j) < Fintype.card ι) →
      ∃ a : Fin m → ι → ℝ,
        Orthonormal ℝ (fun l => ∑ i, a l i • v i) ∧
        ∀ l i, |a l i| ≤ orthonormalCoefficientBound A ℓ m := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun l => Fin.elim0 l, Orthonormal.of_isEmpty _, ?_⟩
      intro l
      exact Fin.elim0 l
    | succ m ih =>
      intro hm
      obtain ⟨a, ha, hab⟩ := ih (fun j hj => hm j (Nat.lt_succ_of_lt hj))
      obtain ⟨c, hc, hcb⟩ := ha.exists_bounded_extension_of_separated hA hℓ hv hsep hab
        (hm m (Nat.lt_succ_self m))
      refine ⟨Matrix.vecCons c a, ?_, ?_⟩
      · have he : (fun l => ∑ i, Matrix.vecCons c a l i • v i) =
            Matrix.vecCons (∑ i, c i • v i) (fun l => ∑ i, a l i • v i) := by
          funext l
          exact Fin.cases rfl (fun _ => rfl) l
        rw [he]
        exact hc
      · intro l i
        refine Fin.cases ?_ (fun j => ?_) l
        · exact (hcb i).trans (le_max_right _ _)
        · exact (hab j i).trans (le_max_left _ _)
  apply haux (k + 1)
  intro j hj
  refine lt_of_le_of_lt (Nat.ceil_mono ?_) hcard
  exact pow_le_pow_right₀ (by
    have : 0 ≤ 16 * A / ℓ := by positivity
    linarith)
    (Nat.le_of_lt_succ hj)

/-- A bound in the power-law form used in Bamler III. The explicit choice
`C₀(A,k) = 2*(16*A+1)^k` works, with no dependence on the family or space.
The hypotheses are slightly more general than the paper's `A ≥ 1`. -/
theorem exists_orthonormal_combinations_of_card_ge
    {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι]
    {v : ι → V} {A ℓ : ℝ} (k : ℕ)
    (hA : 0 < A) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ A)
    (hsep : Pairwise (fun i j => ℓ ≤ dist (v i) (v j)))
    (hcard : 2 * (16 * A + 1) ^ k * (ℓ⁻¹) ^ k ≤ (Fintype.card ι : ℝ)) :
    ∃ a : Fin (k + 1) → ι → ℝ,
      Orthonormal ℝ (fun l => ∑ i, a l i • v i) ∧
      ∀ l i, |a l i| ≤ orthonormalCoefficientBound A ℓ (k + 1) := by
  apply exists_orthonormal_combinations_of_card_lt k hA hℓ hv hsep
  have hbase : 1 ≤ 16 * A / ℓ + 1 := by
    have : 0 ≤ 16 * A / ℓ := by positivity
    linarith
  have hratio : 16 * A / ℓ + 1 ≤ (16 * A + 1) / ℓ := by
    apply (le_div_iff₀ hℓ).mpr
    field_simp
    linarith only [hℓ1]
  have hpow : (16 * A / ℓ + 1) ^ k ≤ (16 * A + 1) ^ k * (ℓ⁻¹) ^ k := by
    simpa only [div_eq_mul_inv, mul_pow] using
      pow_le_pow_left₀ (zero_le_one.trans hbase) hratio k
  have hone : 1 ≤ (16 * A / ℓ + 1) ^ k := one_le_pow₀ hbase
  have hceil := Nat.ceil_lt_add_one (pow_nonneg (zero_le_one.trans hbase) k)
  have hh : (Nat.ceil ((16 * A / ℓ + 1) ^ k) : ℝ) < (Fintype.card ι : ℝ) := by
    nlinarith only [hceil, hone, hpow, hcard]
  exact_mod_cast hh

end InnerProductSpace
