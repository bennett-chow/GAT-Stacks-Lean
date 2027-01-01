/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.CovectorMassDerivative
import RicciFlow.Analysis.Parabolic.MovingMass.ReversedVectorMassDerivative
import DifferentialGeometry.Geometry.Flow.RicciFlow.Equations.VolumeDensity

/-! SOURCE bodies for the actual forward/reversed metric and volume derivatives. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open scoped ContDiff Manifold Topology
namespace Pro.MovingMass
open Pro.MovingHodge Yuan.MovingSourceTrace
universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [I.Boundaryless] {D : RealTimeInterval}

omit [SigmaCompactSpace M] in
/-- The solution's Ricci field is the native metric Ricci tensor, not an independent port. -/
theorem metric_pair_derivative_source
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {t : ℝ} (ht : t ∈ D.regular) (x : M)
    (v w : TangentSpace I x) :
    HasDerivAt (fun r => (S.base.metric r).inner x v w)
      (-2 * ricciTensor (S.base.metric t) x v w) t := by
  simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
    metricRicciAt_apply_eq_ricciTensor] using metricDerivAt S hS ⟨t,ht⟩ x v w

/-- Physical density derivative follows from the actual determinant trace theorem. -/
theorem density_time_derivative_source (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (h : SmoothRiemannianMetric I M)
    {t : ℝ} (ht : t ∈ D.regular) (x : M) :
    HasDerivAt (fun r => density h (S.base.metric r) x)
      (-S.scalar t x * density h (S.base.metric t) x) t := by
  have hd := hasDerivAt_riemannianVolumeDensity_of_chartGram_contMDiffOn h
    D.regular_isOpen
    (MetricFamilySmoothOn.chartGramMatrix_contDiffOn hS.smoothMetric (Subset.rfl)) ht x
  have htrace := traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow
    S.base.metric (fun y v w => metric_pair_derivative_source S hS ht y v w) x
  simp only [SolutionOn.family_metric] at hd
  rw [htrace] at hd
  change HasDerivAt (fun r => density h (S.base.metric r) x)
    (1 / 2 * (-2 * metricScalarAt (S.base.metric t) x) *
      density h (S.base.metric t) x) t at hd
  convert hd using 1
  dsimp [SolutionOn.scalar, SolutionFamily.scalar]
  ring

omit [SigmaCompactSpace M] in
/-- Reverse clock gives positive Ricci variation of the tangent metric. -/
theorem reversed_metric_pair_derivative_source
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (c τ : ℝ) (ht : c - τ ∈ D.regular) (x : M)
    (v w : TangentSpace I x) :
    HasDerivAt (fun q => (S.base.metric (c - q)).inner x v w)
      (2 * ricciTensor (S.base.metric (c - τ)) x v w) τ := by
  have hd := (metric_pair_derivative_source S hS ht x v w).comp τ
    ((hasDerivAt_const τ c).sub (hasDerivAt_id τ))
  simpa only [Function.comp_def, zero_sub, mul_neg_one, neg_mul, neg_neg] using hd

/-- Reverse clock gives positive scalar-volume variation. -/
theorem reversed_density_derivative_source (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (h : SmoothRiemannianMetric I M)
    (c τ : ℝ) (ht : c - τ ∈ D.regular) (x : M) :
    HasDerivAt (fun q => density h (S.base.metric (c - q)) x)
      (S.scalar (c - τ) x * density h (S.base.metric (c - τ)) x) τ := by
  have hd := (density_time_derivative_source S hS h ht x).comp τ
    ((hasDerivAt_const τ c).sub (hasDerivAt_id τ))
  simpa only [Function.comp_def, zero_sub, mul_neg_one, neg_mul, neg_neg] using hd

/-- The complete reversed physical density-weighted vector integrand has both plus signs. -/
theorem reversed_vector_integrand_derivative_source
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (h : SmoothRiemannianMetric I M) (c τ : ℝ) (ht : c - τ ∈ D.regular)
    (x : M) (v w : TangentSpace I x) :
    HasDerivAt (fun q => density h (S.base.metric (c - q)) x *
      (S.base.metric (c - q)).inner x v w)
      (density h (S.base.metric (c - τ)) x *
        (2*ricciTensor (S.base.metric (c - τ)) x v w +
          S.scalar (c - τ) x * (S.base.metric (c - τ)).inner x v w)) τ := by
  have hd := (reversed_density_derivative_source S hS h c τ ht x).mul
    (reversed_metric_pair_derivative_source S hS c τ ht x v w)
  convert hd using 1
  ring
end Pro.MovingMass
