/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.FiniteCovariantReverseBounds

/-!
# Two-sided same-order norm comparison for finite covariant components

The constants on each compact coordinate set are chosen before the input.
Both directions use only the same finite order m of the scalar function.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology
open FiniteJetBounds
namespace FiniteCovariantComponents
variable {E Idx : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Idx]

/-- The actual finite ordinary jet sum and actual connection component sum
are uniformly equivalent on a compact coordinate set, with the constants
chosen before every scalar function of the original finite regularity. -/
theorem exists_coordinate_covariant_norm_equivalence {U K : Set E} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (b : Module.Basis Idx ℝ E)
    (Γ : E → Idx → Idx → Idx → ℝ)
    (hΓ : ∀ i j k, ContDiffOn ℝ ∞ (fun x => Γ x i j k) U) (m : ℕ) :
    ∃ C > 0, ∀ f : E → ℝ, ContDiffOn ℝ m f U → ∀ x ∈ K,
      coordinateCovariantSum b Γ m f x ≤ C * jetSum m f x ∧
      jetSum m f x ≤ C * coordinateCovariantSum b Γ m f x := by
  classical
  choose A hA ha using fun j : ℕ =>
    exists_coordinateIterate_jet_bound hU hK hKU b Γ hΓ j 0
  obtain ⟨B, hB, hb⟩ := exists_coordinateIterate_reverse_jet_bound hU hK hKU b Γ hΓ m 0
  let D : ℝ := ∑ j ∈ Finset.range (m + 1),
    (Fintype.card (Fin (0 + j) → Idx) : ℝ) * A j
  have hD : 0 ≤ D := Finset.sum_nonneg (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hA j))
  let R : ℝ := (m + 1 : ℕ) * B
  have hR : 0 ≤ R := mul_nonneg (Nat.cast_nonneg _) hB
  refine ⟨1 + D + R, by positivity, fun f hf x hx => ⟨?_, ?_⟩⟩
  · have hforward : coordinateCovariantSum b Γ m f x ≤ D * jetSum m f x := by
      unfold coordinateCovariantSum
      dsimp only [D]
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j hj
      have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hfj : ContDiffOn ℝ (j + 0 : ℕ) f U := hf.of_le (by exact_mod_cast
        (show j + 0 ≤ m by omega))
      have hpoint (a : Fin (0 + j) → Idx) :
          ‖coordinateIterate b Γ (fun y (_ : Fin 0 → Idx) => f y) j x a‖ ≤
            A j * jetSum m f x := by
        have h := ha j f hfj x hx a 0 le_rfl
        simp only [norm_iteratedFDeriv_zero, Nat.add_zero] at h
        exact h.trans (mul_le_mul_of_nonneg_left (jetSum_mono hjm f x) (hA j))
      exact (Finset.sum_le_sum (fun a _ => hpoint a)).trans_eq (by simp [mul_assoc])
    exact hforward.trans (mul_le_mul_of_nonneg_right (by linarith) (jetSum_nonneg _ _ _))
  · have hreverse : jetSum m f x ≤ R * coordinateCovariantSum b Γ m f x := by
      unfold jetSum
      have hpoint (k : ℕ) (hk : k ≤ m) : ‖iteratedFDeriv ℝ k f x‖ ≤
          B * coordinateCovariantSum b Γ m f x := by
        simpa only [coordinateIterate_zero, Nat.zero_add] using
          hb f (by simpa only [Nat.zero_add] using hf) x hx (fun j => Fin.elim0 j) k hk
      exact (Finset.sum_le_sum (fun k hk => hpoint k
        (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))).trans_eq (by simp [R, mul_assoc])
    exact hreverse.trans (mul_le_mul_of_nonneg_right (by linarith)
      (coordinateCovariantSum_nonneg _ _ _ _ _))

end FiniteCovariantComponents
