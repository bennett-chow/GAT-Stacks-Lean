import Continuation.DiracFirstJetImage.UniformImageBound

/-! Restriction of a proved actual graph estimate to the original smooth carrier. -/
namespace Smoothability.DiracFirstJetImage
open scoped NNReal

/-- Isometric inclusions and exact operator compatibility restrict the same
Hilbert graph estimate to its original smooth sections. -/
theorem exists_smooth_graph_bound {X Y V H K : Type*}
    [Norm X] [Norm Y] [Norm V] [Norm H] [Norm K]
    (e : X → V) (D : V → K) (i : V → H) (T : X → Y) (j : Y → K) (k : X → H)
    (hD : ∀ x, D (e x) = j (T x)) (hi : ∀ x, i (e x) = k x)
    (hj : ∀ y, ‖j y‖ = ‖y‖) (hk : ∀ x, ‖k x‖ = ‖x‖)
    (hgraph : ∃ C : ℝ≥0, ∀ u, ‖u‖ ≤ (C : ℝ) * (‖D u‖ + ‖i u‖)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖e x‖ ≤ C * (‖T x‖ + ‖x‖) := by
  obtain ⟨C, hC⟩ := hgraph
  refine ⟨C, C.coe_nonneg, ?_⟩
  intro x
  have h := hC (e x)
  simpa only [hD x, hi x, hj, hk] using h

/-- Compose graph and first-jet image bounds while preserving both original
input graph terms. All constants precede the input. -/
theorem exists_two_term_graph_bound {S : Type*} (H D L N M : S → ℝ)
    (hM : ∀ s, 0 ≤ M s)
    (hH : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, H s ≤ C * (D s + L s))
    (hD : ∃ B : ℝ, 0 ≤ B ∧ ∀ s, D s ≤ B * (N s + M s))
    (hL : ∃ A : ℝ, 0 ≤ A ∧ ∀ s, L s ≤ A * N s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, H s ≤ C * (N s + M s) := by
  obtain ⟨C, hC, hH⟩ := hH
  obtain ⟨B, hB, hD⟩ := hD
  obtain ⟨A, hA, hL⟩ := hL
  refine ⟨C * (B + A), mul_nonneg hC (add_nonneg hB hA), ?_⟩
  intro s
  have hsum : D s + L s ≤ (B + A) * (N s + M s) := by
    have h := add_le_add (hD s) (hL s)
    nlinarith [mul_nonneg hA (hM s)]
  exact (hH s).trans
    ((mul_le_mul_of_nonneg_left hsum hC).trans_eq (mul_assoc C _ _).symm)
end Smoothability.DiracFirstJetImage
