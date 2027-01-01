/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClassicalModel

/-! # A negative-reference old slab for every strict pre-extinction band -/
noncomputable section
open Set
namespace RicciFlow.VolumeDichotomy

/-- Including model time zero in the comparison window makes the reference
time negative. The same old regular slab then contains the entire requested
band and the closed-source rescaling origin, before choosing any datum. -/
theorem exists_closed_forward_reference_window {Q a b : ℝ} (hQ : 0 < Q) (hb : b < Q) :
    ∃ (α : ℝ) (_hα : α < 1) (n : ℕ), α ≤ -1 ∧
      ∀ s ∈ Icc (min a 0) (max b 0),
        α+(1-α)*(s/Q) ∈ (classicalSlab n).regular := by
  let B := max b 0
  let d := 1-B/Q
  have hBQ : B < Q := max_lt hb hQ
  have hd : 0 < d := sub_pos.mpr ((div_lt_one hQ).mpr hBQ)
  have hd₁ : d ≤ 1 := by
    dsimp only [d]
    have hB : 0 ≤ B := le_max_right _ _
    linarith [div_nonneg hB hQ.le]
  let α := 1-2/d
  have hα : α < 1 := by dsimp only [α]; linarith [div_pos (by norm_num : (0:ℝ)<2) hd]
  have hα₁ : α ≤ -1 := by
    have hh := (le_div_iff₀ hd).mpr (show (2:ℝ)*d ≤ 2 by linarith)
    dsimp only [α]
    linarith
  let τ := fun s : ℝ => α+(1-α)*(s/Q)
  have hτB : τ B = -1 := by
    have hBd : B/Q = 1-d := by dsimp only [d]; ring
    dsimp only [τ,α]
    rw [hBd]
    field_simp [hd.ne']
    ring
  obtain ⟨n, hn⟩ := exists_nat_gt (-(τ (min a 0)))
  refine ⟨α, hα, n, hα₁, ?_⟩
  intro s hs
  have hlo : τ (min a 0) ≤ τ s := add_le_add (le_refl α)
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs.1 hQ.le) (sub_pos.mpr hα).le)
  have hhi : τ s ≤ τ B := add_le_add (le_refl α)
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs.2 hQ.le) (sub_pos.mpr hα).le)
  change -((n:ℝ)+1) < τ s ∧ τ s < 0
  rw [hτB] at hhi
  constructor <;> linarith

end RicciFlow.VolumeDichotomy
