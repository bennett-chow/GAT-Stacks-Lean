import IndexTheory.Analysis.ShiftedPotentialResolvent
import IndexTheory.Analysis.CompactSelfAdjointReducedResolvent

/-! # Green operators from shifted variational resolvents

The existing reduced inverse at the reciprocal shift constructs the Green
operator. All its equations remain tied to the original energy inclusion and
potential; no eigenfunction-series reconstruction is needed.
-/
noncomputable section
open Module.End
open scoped RealInnerProductSpace
namespace IndexTheory.Analysis
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (j : V →L[ℝ] H) (hj : IsCompactOperator j)
  (W : H →L[ℝ] H) (hW : W.toLinearMap.IsSymmetric) {c : ℝ} (hc : ‖W‖ + 1 ≤ c)

omit [CompleteSpace H] in
private theorem potentialShift_ne_zero (W : H →L[ℝ] H) {c : ℝ}
    (hc : ‖W‖ + 1 ≤ c) : c ≠ 0 := by
  have := norm_nonneg W
  linarith

private def potentialReducedResolvent :=
  compactSelfAdjointReducedResolvent (shiftedPotentialResolvent j W hc)
    (shiftedPotentialResolvent_isCompactOperator j hj W hc)
    (shiftedPotentialResolvent_isSelfAdjoint j W hW hc)
    c⁻¹
    (inv_ne_zero (potentialShift_ne_zero W hc))

private theorem potentialReducedResolvent_commute :
    Commute (shiftedPotentialResolvent j W hc) (potentialReducedResolvent j hj W hW hc) := by
  have hl := compactSelfAdjointReducedResolvent_left
    (shiftedPotentialResolvent j W hc) (shiftedPotentialResolvent_isCompactOperator j hj W hc)
    (shiftedPotentialResolvent_isSelfAdjoint j W hW hc) _
    (inv_ne_zero (potentialShift_ne_zero W hc))
  have hr := compactSelfAdjointReducedResolvent_right
    (shiftedPotentialResolvent j W hc) (shiftedPotentialResolvent_isCompactOperator j hj W hc)
    (shiftedPotentialResolvent_isSelfAdjoint j W hW hc) _
    (inv_ne_zero (potentialShift_ne_zero W hc))
  apply ContinuousLinearMap.ext
  intro x
  have h := congrArg (fun L => L x) (hl.trans hr.symm)
  change c⁻¹ •
      potentialReducedResolvent j hj W hW hc x -
      shiftedPotentialResolvent j W hc (potentialReducedResolvent j hj W hW hc x) =
    potentialReducedResolvent j hj W hW hc
      (c⁻¹ • x -
        shiftedPotentialResolvent j W hc x) at h
  rw [map_sub, map_smul] at h
  exact sub_right_inj.mp h

/-- The bounded Green operator of the unshifted weak energy-plus-potential operator. -/
def shiftedPotentialGreen : H →L[ℝ] H :=
  c⁻¹ •
    (shiftedPotentialResolvent j W hc ∘L potentialReducedResolvent j hj W hW hc)

/-- The Green operator is self-adjoint. -/
theorem shiftedPotentialGreen_isSelfAdjoint : IsSelfAdjoint (shiftedPotentialGreen j hj W hW hc) := by
  have hR := shiftedPotentialResolvent_isSelfAdjoint j W hW hc
  have hS := compactSelfAdjointReducedResolvent_isSelfAdjoint
    (shiftedPotentialResolvent j W hc) (shiftedPotentialResolvent_isCompactOperator j hj W hc)
    hR _ (inv_ne_zero (potentialShift_ne_zero W hc))
  apply LinearMap.IsSymmetric.isSelfAdjoint
  intro x y
  change inner ℝ (c⁻¹ •
      shiftedPotentialResolvent j W hc (potentialReducedResolvent j hj W hW hc x)) y =
    inner ℝ x (c⁻¹ •
      shiftedPotentialResolvent j W hc (potentialReducedResolvent j hj W hW hc y))
  rw [real_inner_smul_left
    (shiftedPotentialResolvent j W hc (potentialReducedResolvent j hj W hW hc x)) y
    c⁻¹,
    real_inner_smul_right x
      (shiftedPotentialResolvent j W hc (potentialReducedResolvent j hj W hW hc y))
      c⁻¹]
  have hr : inner ℝ (shiftedPotentialResolvent j W hc (potentialReducedResolvent j hj W hW hc x)) y =
      inner ℝ (potentialReducedResolvent j hj W hW hc x) (shiftedPotentialResolvent j W hc y) :=
    hR.isSymmetric (potentialReducedResolvent j hj W hW hc x) y
  have hs' : inner ℝ (potentialReducedResolvent j hj W hW hc x) (shiftedPotentialResolvent j W hc y) =
      inner ℝ x (potentialReducedResolvent j hj W hW hc (shiftedPotentialResolvent j W hc y)) :=
    hS.isSymmetric x (shiftedPotentialResolvent j W hc y)
  have hc' : shiftedPotentialResolvent j W hc (potentialReducedResolvent j hj W hW hc y) =
      potentialReducedResolvent j hj W hW hc (shiftedPotentialResolvent j W hc y) :=
    congrArg (fun L => L y) (potentialReducedResolvent_commute j hj W hW hc).eq
  rw [hr, hs', hc']

/-- The Green operator is the actual shifted resolvent of its affine right side. -/
theorem shiftedPotentialGreen_resolvent :
    shiftedPotentialGreen j hj W hW hc = shiftedPotentialResolvent j W hc ∘L
      (1 - (eigenspace (shiftedPotentialResolvent j W hc).toLinearMap
        c⁻¹).starProjection +
        c • shiftedPotentialGreen j hj W hW hc) := by
  have hl := compactSelfAdjointReducedResolvent_left
    (shiftedPotentialResolvent j W hc) (shiftedPotentialResolvent_isCompactOperator j hj W hc)
    (shiftedPotentialResolvent_isSelfAdjoint j W hW hc) _
    (inv_ne_zero (potentialShift_ne_zero W hc))
  apply ContinuousLinearMap.ext
  intro x
  have h := congrArg (fun L => L x) hl
  change c⁻¹ • potentialReducedResolvent j hj W hW hc x -
      shiftedPotentialResolvent j W hc (potentialReducedResolvent j hj W hW hc x) =
    x - (eigenspace (shiftedPotentialResolvent j W hc).toLinearMap
      c⁻¹).starProjection x at h
  change c⁻¹ •
      shiftedPotentialResolvent j W hc (potentialReducedResolvent j hj W hW hc x) =
    shiftedPotentialResolvent j W hc ((x -
      (eigenspace (shiftedPotentialResolvent j W hc).toLinearMap
        c⁻¹).starProjection x) +
      c •
        (c⁻¹ •
          shiftedPotentialResolvent j W hc (potentialReducedResolvent j hj W hW hc x)))
  rw [smul_smul, mul_inv_cancel₀ (potentialShift_ne_zero W hc), one_smul, ← h,
    sub_add_cancel, map_smul]

/-- The Green operator takes values orthogonal to the zero eigenspace of the weak operator. -/
theorem shiftedPotentialGreen_projection_left :
    (eigenspace (shiftedPotentialResolvent j W hc).toLinearMap
      c⁻¹).starProjection ∘L
      shiftedPotentialGreen j hj W hW hc = 0 := by
  have hp := compactSelfAdjointReducedResolvent_projection_left
    (shiftedPotentialResolvent j W hc) (shiftedPotentialResolvent_isCompactOperator j hj W hc)
    (shiftedPotentialResolvent_isSelfAdjoint j W hW hc) _
    (inv_ne_zero (potentialShift_ne_zero W hc))
  apply ContinuousLinearMap.ext
  intro x
  have hp' := congrArg (fun L => L (shiftedPotentialResolvent j W hc x)) hp
  change (eigenspace (shiftedPotentialResolvent j W hc).toLinearMap
      c⁻¹).starProjection
    (potentialReducedResolvent j hj W hW hc (shiftedPotentialResolvent j W hc x)) = 0 at hp'
  change (eigenspace (shiftedPotentialResolvent j W hc).toLinearMap
      c⁻¹).starProjection
    (c⁻¹ •
      shiftedPotentialResolvent j W hc (potentialReducedResolvent j hj W hW hc x)) = 0
  have hc' : shiftedPotentialResolvent j W hc (potentialReducedResolvent j hj W hW hc x) =
      potentialReducedResolvent j hj W hW hc (shiftedPotentialResolvent j W hc x) :=
    congrArg (fun L => L x) (potentialReducedResolvent_commute j hj W hW hc).eq
  rw [map_smul, hc', hp', smul_zero]

/-- The Green operator vanishes on the zero eigenspace of the weak operator. -/
theorem shiftedPotentialGreen_projection_right :
    shiftedPotentialGreen j hj W hW hc ∘L
      (eigenspace (shiftedPotentialResolvent j W hc).toLinearMap
        c⁻¹).starProjection = 0 := by
  have hp := compactSelfAdjointReducedResolvent_projection_right
    (shiftedPotentialResolvent j W hc) (shiftedPotentialResolvent_isCompactOperator j hj W hc)
    (shiftedPotentialResolvent_isSelfAdjoint j W hW hc) _
    (inv_ne_zero (potentialShift_ne_zero W hc))
  apply ContinuousLinearMap.ext
  intro x
  have hp' := congrArg (fun L => L x) hp
  change potentialReducedResolvent j hj W hW hc
    ((eigenspace (shiftedPotentialResolvent j W hc).toLinearMap
      c⁻¹).starProjection x) = 0 at hp'
  change c⁻¹ •
    shiftedPotentialResolvent j W hc (potentialReducedResolvent j hj W hW hc
      ((eigenspace (shiftedPotentialResolvent j W hc).toLinearMap
        c⁻¹).starProjection x)) = 0
  rw [hp', map_zero, smul_zero]

/-- The Green operator with values in the actual energy space. -/
def shiftedPotentialGreenSolution : H →L[ℝ] V :=
  shiftedPotentialSolution j W hc ∘L
    (1 - (eigenspace (shiftedPotentialResolvent j W hc).toLinearMap
      c⁻¹).starProjection +
      c • shiftedPotentialGreen j hj W hW hc)

/-- The energy solution realizes the bounded L² Green operator. -/
theorem shiftedPotentialGreenSolution_inclusion :
    j ∘L shiftedPotentialGreenSolution j hj W hW hc =
      shiftedPotentialGreen j hj W hW hc := by
  rw [shiftedPotentialGreen_resolvent j hj W hW hc]
  rfl

/-- The unshifted variational Green identity against every energy test. -/
theorem shiftedPotentialGreenSolution_spec
    (f : H)
    (v : V) :
    let u := shiftedPotentialGreenSolution j hj W hW hc f
    ⟪u, v⟫ + ⟪W
      (j u), j v⟫ -
      ⟪j u, j v⟫ =
    ⟪f - (eigenspace (shiftedPotentialResolvent j W hc).toLinearMap
      c⁻¹).starProjection f,
      j v⟫ := by
  have h := shiftedPotentialSolution_spec j W hc
    (f - (eigenspace (shiftedPotentialResolvent j W hc).toLinearMap
      c⁻¹).starProjection f +
      c • shiftedPotentialGreen j hj W hW hc f) v
  change ⟪shiftedPotentialGreenSolution j hj W hW hc f, v⟫ +
    ⟪W
      (j (shiftedPotentialGreenSolution j hj W hW hc f)),
      j v⟫ +
    (c - 1) *
      ⟪j (shiftedPotentialGreenSolution j hj W hW hc f),
        j v⟫ = _ at h
  have hu := congrArg (fun L => L f) (shiftedPotentialGreenSolution_inclusion j hj W hW hc)
  simp only [ContinuousLinearMap.comp_apply] at hu
  rw [inner_add_left, real_inner_smul_left (shiftedPotentialGreen j hj W hW hc f)
    (j v) c] at h
  dsimp only
  rw [hu] at h ⊢
  linarith

end IndexTheory.Analysis
