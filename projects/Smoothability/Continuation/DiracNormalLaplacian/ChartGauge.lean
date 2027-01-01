import Continuation.DeterminantCurvature.Chart.CovariantDerivative
import Continuation.SpinCCompatibility.Donor.DiracInverseChart
import Continuation.DiracGaugeTransform.GaugeRegularity

/-! The original bundle covariant derivative in an actual variable frame. -/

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

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- The original covariant derivative in the actual changed frame is precisely `d + G`,
where `G` is the genuine gauge transform and section coordinates use the same inverse frame. -/
theorem chartGauge_covariantDerivative
    (cov : CovariantDerivative I F B)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] {f : V → M} {x : V}
    (hf : MDifferentiableAt 𝓘(ℝ, V) I f x)
    {σ : ∀ y, B y} (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% σ) (f x))
    (he : f x ∈ e.baseSet) (P : V → G ≃L[ℝ] F)
    (hP : DifferentiableAt ℝ (fun y => (P y).toContinuousLinearMap) x) (X : V) :
    (P x).symm (e.continuousLinearMapAt ℝ (f x)
      (cov σ (f x) (mfderiv 𝓘(ℝ, V) I f x
        ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, V)) x).symm X)))) =
      connectionFormCovDeriv (gaugeTransformConnectionForm (chartConnectionForm cov e f) P)
        (fun y => (P y).symm (e.continuousLinearMapAt ℝ (f y) (σ (f y)))) X x := by
  have hcoord : MDifferentiableAt I 𝓘(ℝ, F)
      (fun y => e.continuousLinearMapAt ℝ y (σ y)) (f x) := by
    apply ((e.mdifferentiableAt_section_iff I σ he).mp hσ).congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds he] with y hy
    exact e.continuousLinearMapAt_apply_of_mem ℝ hy (σ y)
  have hv : DifferentiableAt ℝ (fun y => e.continuousLinearMapAt ℝ (f y) (σ (f y))) x :=
    mdifferentiableAt_iff_differentiableAt.mp (hcoord.comp x hf)
  have hQ : DifferentiableAt ℝ (fun y => (P y).symm.toContinuousLinearMap) x := by
    simpa only [Function.comp_def, ContinuousLinearMap.inverse_equiv] using
      ((contDiffAt_map_inverse (n := 1) (P x)).differentiableAt (by norm_num)).comp x hP
  let u := fun y => (P y).symm (e.continuousLinearMapAt ℝ (f y) (σ (f y)))
  have hu : DifferentiableAt ℝ u x := hQ.clm_apply hv
  have h := connectionFormCovDeriv_gaugeTransform (A := chartConnectionForm cov e f) hP hu X
  have hfield : (fun y => P y (u y)) =
      (fun y => e.continuousLinearMapAt ℝ (f y) (σ (f y))) := by
    funext y
    exact (P y).apply_symm_apply _
  rw [hfield] at h
  rw [chartConnectionForm_covariantDerivative cov e hf hσ he X]
  exact h.symm

end
end IndexTheory.Index
