import Continuation.DeterminantThom.Calibration.SmoothContinuousSimplex

/-! Forgetting the smooth extension loses no data from the actual simplex subtype. -/
noncomputable section
open CategoryTheory
open scoped Manifold ContDiff Simplicial
namespace IndexTheory.DeRham.SmoothSimplex
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}

theorem toContinuousSimplex_injective :
    Function.Injective (toContinuousSimplex (I := I) (M := M) (k := k)) := by
  intro σ τ h
  apply SmoothSimplex.ext
  intro x
  have he := congrArg (fun f : C(Convexity.StdSimplex ℝ (Fin (k + 1)), M) =>
    f (stdSimplexAffHomeomorph k x)) h
  simpa only [toContinuousSimplex_apply, Homeomorph.symm_apply_apply] using he

theorem toSingularSimplex_injective :
    Function.Injective (toSingularSimplex (I := I) (M := M) (k := k)) :=
  ((TopCat.of M).toSSetObjEquiv (Opposite.op ⦋k⦌)).symm.injective.comp
    toContinuousSimplex_injective

end IndexTheory.DeRham.SmoothSimplex
