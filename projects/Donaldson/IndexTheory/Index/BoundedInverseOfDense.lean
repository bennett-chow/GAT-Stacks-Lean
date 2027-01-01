import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.Linter

/-!
# A two-sided bounded inverse from injectivity, closed range and dense range

Let `L` be a bounded operator between real Banach spaces. If `L` is injective, its range is
closed and its range is dense, then `L` has a two-sided bounded inverse `T3`. This is the open
mapping theorem via `ContinuousLinearEquiv.ofBijective`.

This is the abstract form of the Coulomb-inverse input S02 of the literal SW theorems, whose
premises are exactly `L ∘ T3 = id` and `T3 ∘ L = id`. With density in hand
(`CoulombDenseRange4`), S02 reduces to injectivity on the Coulomb slice and closedness of the
range.
-/
noncomputable section
set_option autoImplicit false
namespace IndexTheory.Index.BoundedInverseOfDense

/-- **Bounded two-sided inverse from injectivity, closed range and dense range.** -/
theorem exists_inverse_of_injective_closed_dense {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (L : X →L[ℝ] Y) (hinj : Function.Injective L) (hclosed : IsClosed (Set.range L))
    (hdense : DenseRange L) :
    ∃ T3 : Y →L[ℝ] X, L.comp T3 = ContinuousLinearMap.id ℝ Y ∧
      T3.comp L = ContinuousLinearMap.id ℝ X := by
  have hsurj : Function.Surjective L := by
    intro y
    have hy : y ∈ closure (Set.range L) := hdense y
    rw [hclosed.closure_eq] at hy
    exact hy
  let e := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj)
  refine ⟨e.symm.toContinuousLinearMap, ?_, ?_⟩
  · ext y
    exact e.apply_symm_apply y
  · ext x
    exact e.symm_apply_apply x

end IndexTheory.Index.BoundedInverseOfDense
#lint- only unusedArguments simpNF checkType synTaut
