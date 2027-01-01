import Mathlib.Basic.Real.Basic

/-! Numeric composition of proved lift, image and lower estimates.
All constants precede every input; no geometric estimate is introduced here. -/
namespace Smoothability.DiracSmoothH3

/-- An exact recovered jet inherits a bound through a genuine lower estimate on the lift. -/
theorem exists_recovered_jet_bound {S T : Type*} (L : S → T)
    (f : S → ℝ) (Q H R D : T → ℝ) (N M : S → ℝ)
    (hrec : ∀ s, Q (L s) = f s)
    (hQ : ∃ K : ℝ, 0 ≤ K ∧ ∀ t, Q t ≤ K * R t)
    (hR : ∃ P : ℝ, 0 ≤ P ∧ ∀ t, R t ≤ P * (H t + D t))
    (hH : ∃ A : ℝ, 0 ≤ A ∧ ∀ s, H (L s) ≤ A * N s)
    (hD : ∃ B : ℝ, 0 ≤ B ∧ ∀ s, D (L s) ≤ B * (N s + M s))
    (hM : ∀ s, 0 ≤ M s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, f s ≤ C * (N s + M s) := by
  obtain ⟨K, hK, hQ⟩ := hQ
  obtain ⟨P, hP, hR⟩ := hR
  obtain ⟨A, hA, hH⟩ := hH
  obtain ⟨B, hB, hD⟩ := hD
  refine ⟨K * (P * (A + B)),
    mul_nonneg hK (mul_nonneg hP (add_nonneg hA hB)), ?_⟩
  intro s
  have hh := (hH s).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hM s)) hA)
  have hs : H (L s) + D (L s) ≤ (A + B) * (N s + M s) :=
    (add_le_add hh (hD s)).trans_eq (add_mul A B (N s + M s)).symm
  calc
    f s = Q (L s) := (hrec s).symm
    _ ≤ K * R (L s) := hQ (L s)
    _ ≤ K * (P * (H (L s) + D (L s))) :=
      mul_le_mul_of_nonneg_left (hR (L s)) hK
    _ ≤ K * (P * ((A + B) * (N s + M s))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hP) hK
    _ = (K * (P * (A + B))) * (N s + M s) := by
      simp only [mul_assoc]

end Smoothability.DiracSmoothH3
