import IndexTheory.Hodge.HodgeEnergy
import IndexTheory.Tensor.ClosedZeroForm
import IndexTheory.Integration.ZeroFormL2Pairing
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Harmonic functions and componentwise Poisson compatibility

A harmonic function is locally constant, with no connectedness hypothesis.
The source of a Poisson equation must have integral zero on each connected
component, not merely on the entire manifold.
-/
noncomputable section
set_option autoImplicit false
open Manifold MeasureTheory Set DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff Topology
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Harmonic zero-forms are precisely locally constant functions, in every
finite dimension, including zero, without assuming connectedness. -/
theorem metricHodgeLaplacian_zero_eq_zero_iff_isLocallyConstant
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 0) :
    metricHodgeLaplacian g 0 α = 0 ↔ IsLocallyConstant (toFunction α) := by
  rw [metricHodgeLaplacian_zero_eq_zero_iff, exteriorDerivative_zeroForm_eq_zero_iff]

/-- Every Laplacian is orthogonal to every locally constant smooth function. -/
theorem metricFormL2Inner_hodgeLaplacian_zero_of_isLocallyConstant
    (g : SmoothRiemannianMetric I M) (α β : DifferentialForm I M 0)
    (hβ : IsLocallyConstant (toFunction β)) :
    metricFormL2Inner g (metricHodgeLaplacian g 0 α) β = 0 := by
  rw [metricHodgeLaplacian_zero_pairing,
    (exteriorDerivative_zeroForm_eq_zero_iff β).2 hβ, metricFormL2Inner_zero_right]

/-- The integral of a scalar Hodge Laplacian vanishes on any union of connected
components that is clopen. -/
theorem integral_hodgeLaplacian_zeroForm_of_isClopen
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 0)
    {U : Set M} (hU : IsClopen U) :
    (∫ x in U, toFunction (metricHodgeLaplacian g 0 α) x
      ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := I) (M := M) g)) = 0 := by
  classical
  let χ : LocallyConstant M ℝ := (LocallyConstant.const M (1 : ℝ)).indicator hU
  have hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ := by
    intro x
    exact contMDiffAt_const.congr_of_eventuallyEq (χ.isLocallyConstant.eventually_eq x)
  have hz := metricFormL2Inner_hodgeLaplacian_zero_of_isLocallyConstant g α (ofFunction χ hχ)
    (by
      rw [toFunction_ofFunction]
      change IsLocallyConstant χ.toFun
      exact χ.isLocallyConstant)
  rw [metricFormL2Inner_zeroForm, toFunction_ofFunction] at hz
  have he : (fun x => toFunction (metricHodgeLaplacian g 0 α) x * χ x) =
      U.indicator (toFunction (metricHodgeLaplacian g 0 α)) := by
    funext x
    by_cases hx : x ∈ U
    · simp [χ, hx]
    · simp [χ, hx]
  rw [he, integral_indicator hU.isOpen.measurableSet] at hz
  exact hz

/-- A necessary Poisson compatibility condition is zero mean on each actual
connected component, including disconnected and zero-dimensional manifolds. -/
theorem integral_hodgeLaplacian_zeroForm_connectedComponent
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 0) (x₀ : M) :
    (∫ x in connectedComponent x₀, toFunction (metricHodgeLaplacian g 0 α) x
      ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := I) (M := M) g)) = 0 := by
  let : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  exact integral_hodgeLaplacian_zeroForm_of_isClopen g α isClopen_connectedComponent

/-- The prescribed right-hand side of a solvable Poisson equation has zero
integral separately on every connected component. -/
theorem poisson_zeroForm_componentwise_compatibility
    (g : SmoothRiemannianMetric I M) (α f : DifferentialForm I M 0)
    (h : metricHodgeLaplacian g 0 α = f) (x₀ : M) :
    (∫ x in connectedComponent x₀, toFunction f x
      ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := I) (M := M) g)) = 0 := by
  rw [← h]
  exact integral_hodgeLaplacian_zeroForm_connectedComponent g α x₀

end IndexTheory
