import IndexTheory.Analysis.ShiftedPotentialGreen

/-! # Smooth-core identities for shifted potential Green operators

The Green inverse law follows directly from the actual resolvent equation. No
unbounded-operator domain or additional spectral reconstruction is introduced.
-/
noncomputable section
open Module.End
namespace IndexTheory.Analysis
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Any vector satisfying the actual shifted equation has its harmonic
complement recovered by Green. -/
theorem shiftedPotentialGreen_eq_sub_projection_of_resolvent_eq
    (j : V →L[ℝ] H) (hj : IsCompactOperator j)
    (W : H →L[ℝ] H) (hW : W.toLinearMap.IsSymmetric) {c : ℝ} (hc : ‖W‖ + 1 ≤ c)
    (u f : H) (hu : shiftedPotentialResolvent j W hc (f + c • u) = u) :
    shiftedPotentialGreen j hj W hW hc f =
      u - (eigenspace (shiftedPotentialResolvent j W hc).toLinearMap c⁻¹).starProjection u := by
  have hcn : c ≠ 0 := by have := norm_nonneg W; linarith
  let R := shiftedPotentialResolvent j W hc
  let S := compactSelfAdjointReducedResolvent R
    (shiftedPotentialResolvent_isCompactOperator j hj W hc)
    (shiftedPotentialResolvent_isSelfAdjoint j W hW hc) c⁻¹ (inv_ne_zero hcn)
  have hl := compactSelfAdjointReducedResolvent_left R
    (shiftedPotentialResolvent_isCompactOperator j hj W hc)
    (shiftedPotentialResolvent_isSelfAdjoint j W hW hc) c⁻¹ (inv_ne_zero hcn)
  have hr := compactSelfAdjointReducedResolvent_right R
    (shiftedPotentialResolvent_isCompactOperator j hj W hc)
    (shiftedPotentialResolvent_isSelfAdjoint j W hW hc) c⁻¹ (inv_ne_zero hcn)
  have hcomm : R (S f) = S (R f) := by
    have he := congrArg (fun A => A f) (hl.trans hr.symm)
    change c⁻¹ • S f - R (S f) = S (c⁻¹ • f - R f) at he
    rw [map_sub, map_smul] at he
    exact sub_right_inj.mp he
  have hRu : c⁻¹ • R f = c⁻¹ • u - R u := by
    have he : R f = u - c • R u := by
      rw [map_add, map_smul] at hu
      exact eq_sub_of_add_eq hu
    rw [he, smul_sub, smul_smul, inv_mul_cancel₀ hcn, one_smul]
  calc
    shiftedPotentialGreen j hj W hW hc f = c⁻¹ • R (S f) := rfl
    _ = S (c⁻¹ • R f) := by rw [hcomm, map_smul]
    _ = S (c⁻¹ • u - R u) := congrArg S hRu
    _ = _ := congrArg (fun A => A u) hr

end IndexTheory.Analysis
