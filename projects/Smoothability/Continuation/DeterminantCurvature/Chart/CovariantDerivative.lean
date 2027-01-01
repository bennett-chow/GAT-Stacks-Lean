import Continuation.DeterminantCurvature.Chart.ConnectionForm
import Continuation.SpinCCompatibility.Donor.DiracInverseChart

/-! Selected original chart-curvature slice. See the project notes and provenance.json. -/

open Bundle Filter Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : M → Type*} [TopologicalSpace (TotalSpace F B)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module ℝ (B x)]
  [∀ x, TopologicalSpace (B x)] [∀ x, IsTopologicalAddGroup (B x)]
  [∀ x, ContinuousSMul ℝ (B x)] [FiberBundle F B] [VectorBundle ℝ F B]
  [ContMDiffVectorBundle ∞ F B I]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- The actual covariant derivative, transported along a parameter map, has
the chart formula `d + A`. -/
theorem chartConnectionForm_covariantDerivative
    (cov : CovariantDerivative I F B)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] {f : V → M} {x : V}
    (hf : MDifferentiableAt 𝓘(ℝ, V) I f x)
    {s : ∀ y, B y} (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% s) (f x))
    (he : f x ∈ e.baseSet) (X : V) :
    e.continuousLinearMapAt ℝ (f x)
      (cov s (f x) (mfderiv 𝓘(ℝ, V) I f x
        ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, V)) x).symm X))) =
      connectionFormCovDeriv (chartConnectionForm cov e f)
        (fun y => e.continuousLinearMapAt ℝ (f y) (s (f y))) X x := by
  have hcoord : MDifferentiableAt I 𝓘(ℝ, F)
      (fun y => e.continuousLinearMapAt ℝ y (s y)) (f x) := by
    apply ((e.mdifferentiableAt_section_iff I s he).mp hs).congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds he] with y hy
    exact e.continuousLinearMapAt_apply_of_mem ℝ hy (s y)
  have hd := mvfderiv_comp_apply x hcoord hf
    ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, V)) x).symm X)
  rw [mvfderiv_model_apply_eq_fderiv, ContinuousLinearEquiv.apply_symm_apply] at hd
  rw [cov.covariant_derivative_coord e he hs]
  exact congrArg (fun z : F => z + cov.connectionForm e (f x)
    (mfderiv 𝓘(ℝ, V) I f x
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, V)) x).symm X))
    (e.continuousLinearMapAt ℝ (f x) (s (f x)))) hd.symm

end
end IndexTheory.Index
