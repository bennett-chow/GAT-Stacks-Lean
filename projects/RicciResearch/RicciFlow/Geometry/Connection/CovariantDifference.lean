/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.Agreement.Nabla0SFunAgreement
import DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.MetricConnectionDifference
import DifferentialGeometry.Bundle.ContinuousLinearMapSection.ParametricSmoothness
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Defs

/-!
# The difference of metric covariant derivatives as a bundle coefficient

The difference depends only on the value of the tensor at a point. We realize
it as the canonical difference of the two induced tensor connections, followed
by uncurrying. Its smoothness follows from its action on arbitrary smooth
sections. No frame or coordinates enter its definition.
-/

noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Tensor0SNabla
open DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Connection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

/-- The full tensor derivative is the uncurried derivative of the induced
connection on covariant tensors. -/
theorem tensor0SCurry_metricNabla (g : SmoothRiemannianMetric I M) {p : ℕ}
    (T : Tensor0SField (I := I) (M := M) ∞ p) (x : M) :
    tensor0SCurry p x (metricNabla0S g T x) =
      tensor0SCovariantDerivative I M p (LeviCivita g) (fun y => T y) x := by
  apply ContinuousLinearMap.ext
  intro v
  apply tensor0SSpace_ext
  intro slots
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := (TangentSpace I : M → Type _)) x v
  subst hX
  rw [← nabla0SFun_eq_tensor0SCovariantDerivative g p X T x]
  change Tensor0SSpace.eval (tensor0SCurry p x (metricNabla0S g T x) (X x)) slots = _
  rw [TensorMultilinear.tensor0S_curry_apply_eval]
  exact totalNabla0SFun_apply_section p (LeviCivita g) X T x slots

/-- The zero-order coefficient converting the second metric connection to
the first, acting on all-covariant tensors of rank p. -/
def covariantDifferenceFib (g1 g0 : SmoothRiemannianMetric I M) (p : ℕ) (x : M) :
    Tensor0SSpace p I x →L[ℝ] Tensor0SSpace (p + 1) I x :=
  (tensor0SCurry p x).symm.toContinuousLinearMap.comp
    (CovariantDerivative.difference
      (tensor0SCovariantDerivative I M p (LeviCivita g1))
      (tensor0SCovariantDerivative I M p (LeviCivita g0)) x)

/-- Applying the coefficient to a smooth tensor gives exactly the difference
of its two covariant derivatives. -/
theorem covariantDifferenceFib_apply (g1 g0 : SmoothRiemannianMetric I M) {p : ℕ}
    (T : Tensor0SField (I := I) (M := M) ∞ p) (x : M) :
    covariantDifferenceFib g1 g0 p x (T x) =
      metricNabla0S g1 T x - metricNabla0S g0 T x := by
  apply (tensor0SCurry p x).injective
  rw [covariantDifferenceFib, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    map_sub, tensor0SCurry_metricNabla, tensor0SCurry_metricNabla]
  exact IsCovariantDerivativeOn.difference_apply
    _ _ (hσ := (T.contMDiff x).mdifferentiableAt (by simp))

/-- The connection difference is a smooth bundle homomorphism. -/
theorem covariantDifferenceFib_contMDiff (g1 g0 : SmoothRiemannianMetric I M) (p : ℕ) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel p (p + 1) ℝ E)) ∞
      (fun x => TotalSpace.mk' (TensorRSModel p (p + 1) ℝ E)
        (E := fun y : M => TensorRSSpace p (p + 1) I y) x
        (covariantDifferenceFib g1 g0 p x)) := by
  apply contMDiff_clm_section_of_pointwise
  intro T
  simpa only [covariantDifferenceFib_apply, ContMDiffSection.coe_sub, Pi.sub_apply] using
    (metricNabla0S g1 T - metricNabla0S g0 T).contMDiff

/-- The same geometric coefficient packaged in the fixed-background
compactly supported tensor API on a closed manifold. -/
def covariantDifferenceCoefficient [CompactSpace M]
    (g0 g1 : SmoothRiemannianMetric I M) (p : ℕ) : SmoothCcTensor g0 p (p + 1) :=
  ⟨⟨covariantDifferenceFib g1 g0 p, covariantDifferenceFib_contMDiff g1 g0 p⟩,
    HasCompactSupport.of_compactSpace _⟩

/-- Equal metrics give a zero connection coefficient on every tensor rank. -/
theorem covariantDifferenceFib_self (g : SmoothRiemannianMetric I M) (p : ℕ) (x : M) :
    covariantDifferenceFib g g p x = 0 := by
  apply ContinuousLinearMap.ext
  intro A
  obtain ⟨T, hT⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := Tensor0SModel p ℝ E) (V := fun y : M => Tensor0SSpace p I y) x A
  rw [← hT, covariantDifferenceFib_apply, sub_self, zero_apply]

omit [BoundarylessManifold I M] in
/-- The second metric Hessian separates into the background Hessian and
three connection corrections. The connection difference in each correction
is zero-order by `covariantDifferenceFib_apply`. -/
theorem metric_hessian_connection_difference (g1 g0 : SmoothRiemannianMetric I M)
    {p : ℕ} (T : Tensor0SField (I := I) (M := M) ∞ p) :
    metricNabla0S g1 (metricNabla0S g1 T) =
      metricNabla0S g0 (metricNabla0S g0 T) +
      metricNabla0S g0 (lapDiffFlux g1 g0 T) +
      lapDiffFlux g1 g0 (metricNabla0S g0 T) +
      lapDiffFlux g1 g0 (lapDiffFlux g1 g0 T) := by
  simp only [lapDiffFlux, metricNabla0S_sub]
  abel

omit [BoundarylessManifold I M] in
/-- The evolving rough Laplacian is the evolving inverse-metric trace of
the background Hessian plus its lower-order connection corrections. -/
theorem rough_laplacian_connection_difference (g1 g0 : SmoothRiemannianMetric I M)
    {p : ℕ} (T : Tensor0SField (I := I) (M := M) ∞ p) :
    roughLap0SField g1 T = metricTraceFirstTwoField g1
      (metricNabla0S g0 (metricNabla0S g0 T) +
        metricNabla0S g0 (lapDiffFlux g1 g0 T) +
        lapDiffFlux g1 g0 (metricNabla0S g0 T) +
        lapDiffFlux g1 g0 (lapDiffFlux g1 g0 T)) := by
  change metricTraceFirstTwoField g1 (metricNabla0S g1 (metricNabla0S g1 T)) = _
  rw [metric_hessian_connection_difference g1 g0]

end RicciFlow.Geometry.Connection
