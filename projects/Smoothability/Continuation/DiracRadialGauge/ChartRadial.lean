import Continuation.DiracRadialGauge.RadialCurvature
import Continuation.DeterminantCurvature.Chart.IntrinsicComparison

/-! The radial first jet expressed through the original intrinsic connection curvature. -/

open Bundle Filter Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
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

/-- In a radial chart, the first connection jet recovers half the original intrinsic curvature.
The radial premise concerns the actual chart coefficients; it does not assume
a curvature formula. -/
theorem fderiv_chartConnectionForm_eq_half_riemannOp_of_radial [I.Boundaryless]
    (cov : CovariantDerivative I F B) [hcov : cov.ContMDiffCovariantDerivative ∞]
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] {f : V → M}
    (hf : ContMDiffAt 𝓘(ℝ, V) I ∞ f 0) (he : f 0 ∈ e.baseSet)
    (hrad : ∀ᶠ x in 𝓝 (0 : V), chartConnectionForm cov e f x x = 0)
    (X Y : V) (u : F) :
    fderiv ℝ (chartConnectionForm cov e f) 0 X Y u =
      (1 / 2 : ℝ) • e.continuousLinearMapAt ℝ (f 0)
        (riemannOp cov (f 0)
          (mfderiv 𝓘(ℝ, V) I f 0
            ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, V)) 0).symm X))
          (mfderiv 𝓘(ℝ, V) I f 0
            ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, V)) 0).symm Y))
          (e.symmL ℝ (f 0) u)) := by
  have h := fderiv_connectionForm_eq_half_curvature_of_radial
    ((contDiffAt_chartConnectionForm cov hcov e hf he).differentiableAt (by simp))
    hrad X Y
  have hu := congrArg (fun L : F →L[ℝ] F => L u) h
  simpa only [smul_apply, connectionFormCurvatureEnd_apply,
    chartConnectionCurvature_eq_riemannOp cov e hf he] using hu

end
end IndexTheory.Index
