import Continuation.DiracRadialGauge.All
import Mathlib.Tactic.Ring

/-! Intrinsic curvature and a nonzero planar radial connection consume the public API. -/
noncomputable section
open Filter
open scoped Topology
namespace DiracRadialGaugeConsumer

private local instance planarTargetAdd :
    AddCommGroup ((Fin 2 → ℝ) →L[ℝ] ℝ →L[ℝ] ℝ) := inferInstance

private local instance planarTargetTopological :
    IsTopologicalAddGroup ((Fin 2 → ℝ) →L[ℝ] ℝ →L[ℝ] ℝ) := inferInstance

private def planarForm : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).smulRight
      ((ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).smulRight
        (ContinuousLinearMap.id ℝ ℝ)) -
    (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).smulRight
      ((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).smulRight
        (ContinuousLinearMap.id ℝ ℝ))

private theorem planarForm_radial (x : Fin 2 → ℝ) : planarForm x x = 0 := by
  apply ContinuousLinearMap.ext
  intro z
  simp [planarForm]
  ring

example : fderiv ℝ planarForm 0 (Pi.single 0 1) (Pi.single 1 1) =
    (1 / 2 : ℝ) • IndexTheory.Index.connectionFormCurvatureEnd
      planarForm 0 (Pi.single 0 1) (Pi.single 1 1) :=
  IndexTheory.Index.fderiv_connectionForm_eq_half_curvature_of_radial
    planarForm.differentiableAt (Filter.Eventually.of_forall planarForm_radial) _ _

example : IndexTheory.Index.connectionFormCurvatureEnd
    planarForm 0 (Pi.single 0 1) (Pi.single 1 1) 1 = 2 := by
  have hd : fderiv ℝ planarForm 0 = planarForm := planarForm.hasFDerivAt.fderiv
  rw [IndexTheory.Index.connectionFormCurvatureEnd, hd]
  norm_num [planarForm]

end DiracRadialGaugeConsumer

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
example [I.Boundaryless]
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
          (e.symmL ℝ (f 0) u)) :=
  fderiv_chartConnectionForm_eq_half_riemannOp_of_radial cov e hf he hrad X Y u

end
end IndexTheory.Index
