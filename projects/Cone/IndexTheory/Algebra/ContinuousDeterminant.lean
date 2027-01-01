import DifferentialGeometry.Tensor.Alternating.Orientation

/-! # The continuous alternating determinant of a finite basis -/
noncomputable section
open Module

namespace Module.Basis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}

/-- The determinant of a finite basis as a continuous alternating form. -/
def continuousDet (b : Basis (Fin n) ℝ E) : E [⋀^Fin n]→L[ℝ] ℝ where
  toAlternatingMap := b.det
  cont := DifferentialGeometry.ContinuousAlternatingMap.continuous_topForm
    (by simpa using finrank_eq_card_basis b) b.det

@[simp] theorem continuousDet_apply (b : Basis (Fin n) ℝ E) (v : Fin n → E) :
    b.continuousDet v = b.det v := rfl

end Module.Basis
