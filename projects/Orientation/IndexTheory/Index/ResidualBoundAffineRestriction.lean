import IndexTheory.Index.ResidualBoundCompletion
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.ResidualBoundAffineRestriction

/-- Restrict a proved full-field bound to an affine coefficient slice and
physical shifted spinor, preserving the literal signed curvature map. -/
theorem restrict_to_affine_slice
    {A E P F R V : Type*} [Add A] [Add E] [Zero F] [Norm V]
    (d : A × E → F) (f : A × E → R) (fa : A → A → E → R)
    (i : E → V) (j : P → A)
    (h : ∀ η, ∃ B : ℝ, 0 ≤ B ∧ ∀ a s,
      d (a,s)=0 → f (a,s)=η → ‖i s‖≤B)
    (hf : ∀ b a s, f (b+a,s) = fa b a s)
    (β : A) (u : E) :
    ∀ η, ∃ B : ℝ, 0 ≤ B ∧ ∀ x : P × E,
      d (β+j x.1,u+x.2)=0 → fa β (j x.1) (u+x.2)=η → ‖i (u+x.2)‖≤B := by
  intro η
  obtain ⟨B,hB,hbound⟩ := h η
  refine ⟨B,hB,?_⟩
  intro x hD hF
  apply hbound _ _ hD
  rw [hf]
  exact hF

end IndexTheory.Index.ResidualBoundAffineRestriction
#lint- only unusedArguments simpNF synTaut
