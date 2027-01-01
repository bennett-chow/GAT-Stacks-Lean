import Continuation.DiracAlongCurve.AlongCurve

/-! # Constant fields along constant curves for the original connection -/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I]

/-- An actual fixed vector over a fixed base point is parallel on any time set.
No interval or unique-differentiability assumption is needed. -/
theorem derivAlongWithin_const (cov : CovariantDerivative I F V)
    (x : M) (v : V x) (J : Set ℝ) (t : ℝ) :
    cov.derivAlongWithin (fun _ : ℝ => x) (fun _ => v) J t = 0 := by
  simp only [derivAlongWithin, derivWithin_fun_const, mfderivWithin_const,
    zero_apply, Pi.zero_apply, map_zero, add_zero]

end CovariantDerivative
