import IndexTheory.Index.OrderedWordNorm
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.FirstOrderJetCoordinates4
open Set MeasureTheory OrderedWordNorm
open scoped ENNReal
variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Every literal coordinate word is a summand of the same finite jet norm. -/
theorem word_le_jet (k j : ℕ) (hj : j≤k) (α : Fin j → Fin d) (f : E → F) :
    eLpNorm (orderedPartial j α f) 2 volume ≤ orderedJetNorm k f := by
  exact (Finset.single_le_sum (f := fun β : Fin j → Fin d => eLpNorm (orderedPartial j β f) 2 volume)
    (fun _ _ => bot_le) (Finset.mem_univ α)).trans
    (Finset.single_le_sum (f := fun l => ∑ β : Fin l → Fin d, eLpNorm (orderedPartial l β f) 2 volume)
      (fun _ _ => bot_le) (Finset.mem_range.mpr (by omega)))

/-- The original value coordinate is the zero-order word. -/
theorem value_le_first_jet (f : E → F) : eLpNorm f 2 volume ≤ orderedJetNorm 1 f :=
  word_le_jet 1 0 (by omega) Fin.elim0 f

/-- The original coordinate derivative is exactly an order-one word. -/
theorem derivative_le_first_jet (f : E → F) (r : Fin d) :
    eLpNorm (fun x => fderiv ℝ f x (EuclideanSpace.single r 1)) 2 volume ≤ orderedJetNorm 1 f :=
  word_le_jet 1 1 le_rfl (fun _ => r) f

end IndexTheory.Index.FirstOrderJetCoordinates4
#print axioms IndexTheory.Index.FirstOrderJetCoordinates4.derivative_le_first_jet
#lint- only unusedArguments simpNF synTaut
