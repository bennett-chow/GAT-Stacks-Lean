import IndexTheory.Index.ShiftedPotential

/-!
# Bounded perturbations preserve the weak operator domain

The comparison equation is proved from the produced weak solutions. It gives
the resolvent identity and equality of the actual ranges, with no regularity
assumption. This is the bridge from the perturbed weak problem to an existing
rough-operator realization; smoothness of weak solutions remains separate.
-/

noncomputable section

namespace IndexTheory.Index

open scoped InnerProductSpace RealInnerProductSpace

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Change a bounded potential by moving its difference to the forcing term. -/
theorem potentialWeakSolution_comparison (J : E →L[ℝ] F)
    (V W : F →L[ℝ] F) (f : F) :
    potentialWeakSolution J V f = potentialWeakSolution J W
      (f + (shiftedPotential W - shiftedPotential V) (potentialResolvent J V f)) := by
  apply potentialWeakSolution_unique
  intro v
  have h := potentialWeakSolution_equation J V f v
  simp only [potentialEnergyForm_apply] at h ⊢
  simp only [inner_add_left, sub_apply, inner_sub_left,
    potentialResolvent_apply]
  linarith

/-- The first resolvent identity, as an equality of the actual bounded maps. -/
theorem potentialResolvent_sub (J : E →L[ℝ] F) (V W : F →L[ℝ] F) :
    potentialResolvent J V - potentialResolvent J W =
      (potentialResolvent J W).comp
        ((shiftedPotential W - shiftedPotential V).comp (potentialResolvent J V)) := by
  ext f
  have h := congrArg J (potentialWeakSolution_comparison J V W f)
  change potentialResolvent J V f = potentialResolvent J W
    (f + (shiftedPotential W - shiftedPotential V) (potentialResolvent J V f)) at h
  rw [map_add] at h
  simpa only [sub_apply, ContinuousLinearMap.comp_apply] using
    (sub_eq_iff_eq_add.mpr (h.trans (add_comm _ _)))

/-- Every produced perturbed solution lies in the same weak operator domain. -/
theorem potentialResolvent_range (J : E →L[ℝ] F) (V W : F →L[ℝ] F) :
    LinearMap.range (potentialResolvent J V).toLinearMap =
      LinearMap.range (potentialResolvent J W).toLinearMap := by
  apply le_antisymm
  · rintro u ⟨f, rfl⟩
    refine ⟨f + (shiftedPotential W - shiftedPotential V) (potentialResolvent J V f), ?_⟩
    exact (congrArg J (potentialWeakSolution_comparison J V W f)).symm
  · rintro u ⟨f, rfl⟩
    refine ⟨f + (shiftedPotential V - shiftedPotential W) (potentialResolvent J W f), ?_⟩
    exact (congrArg J (potentialWeakSolution_comparison J W V f)).symm

end IndexTheory.Index
