/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.StdParabolicEstimates
import DifferentialGeometry.Geometry.Connection.MetricTrace.Iterated
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity

/-! # The gradient of the Laplacian is a trace of the third covariant derivative

For a smooth function `f` on a Riemannian manifold of dimension `n`,
`∇(Δf)` is a metric trace of `∇³f`, so `|∇Δf| ≤ n^{3/2} |∇³f|`.
The exponent is the one of DifferentialGeometry's iterated trace bound
`iterCov_metricTrace_normSq_le`; it is not sharp (the sharp constant is `√n`).
-/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Tensor.RSTensor
open scoped Manifold ContDiff Topology

namespace Bamler.StdParabolic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **`|∇Δf| ≤ n^{3/2} |∇³f|`** for a smooth function, with the Levi-Civita Laplacian and the
iterated covariant derivative norms `funDerivNorm`. -/
theorem funDerivNorm_one_laplacian_le (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    funDerivNorm g 1 (laplacian (LeviCivita g) g f) x ≤
      Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 3) * funDerivNorm g 3 f x := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
  have hΔ : ContMDiff I 𝓘(ℝ, ℝ) ∞ (laplacian (LeviCivita g) g f) :=
    contMDiff_laplacian_leviCivita g hf
  have hA := iterCov_zeroTensor_two_eq_hessianSec g
    (Tensor0SField.fromScalarField (∞ : WithTop ℕ∞) f hf) f hf
    (fun z => Tensor0SField.fromScalarField_apply _ f hf z Fin.elim0)
  have hB : ∀ y, metricTraceFirstTwoField g
      (iterCov g 0 (Tensor0SField.fromScalarField (∞ : WithTop ℕ∞) f hf) 2) y Fin.elim0 =
      laplacian (LeviCivita g) g f y := by
    intro y
    rw [metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
      traceFirstTwo_elim0, hA]
    exact ((scalarLap_smooth (leviCivitaConnectionOfMetric g)
      (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally g) g
      (leviCivitaConnectionOfMetric_isMetricCompatible g) f hf).eq_trace).symm
  have hL := iterCov_zeroTensor_one_eq_duSec g _ _ hΔ hB
  have hL' := iterCov_zeroTensor_one_eq_duSec g
    (Tensor0SField.fromScalarField (∞ : WithTop ℕ∞) _ hΔ) _ hΔ
    (fun z => Tensor0SField.fromScalarField_apply _ _ hΔ z Fin.elim0)
  have hbound := iterCov_metricTrace_normSq_le g
    (iterCov g 0 (Tensor0SField.fromScalarField (∞ : WithTop ℕ∞) f hf) 2) 1 x
  rw [hL] at hbound
  simp only [funDerivNorm, hf, hΔ, dite_true]
  rw [hL', ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt hbound

end Bamler.StdParabolic
