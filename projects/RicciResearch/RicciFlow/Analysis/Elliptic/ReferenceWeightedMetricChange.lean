/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarMetricEquiv
import RicciFlow.Analysis.Elliptic.ReferenceWeightedOperator
import RicciFlow.Analysis.Elliptic.WeightedSpectralInverse

/-! The actual weighted Poisson operator on an arbitrary reference Sobolev
scale is conjugate to the same-metric realization by identity on scalar functions. -/

noncomputable section
open DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff
namespace RicciFlow.Analysis

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

/-- Metric change preserves the actual differential operator and averaging
term as an equality of bounded maps, not just on smooth inputs. -/
theorem referenceWeightedPoissonHsOperator_conjugate
    (q g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (k : ℕ) :
    referenceWeightedPoissonHsOperator q g f k =
      (scalarHsMetricEquiv g q k).toContinuousLinearMap.comp
        ((weightedPoissonHsOperator g f k).comp
          (scalarHsMetricEquiv q g (k+2)).toContinuousLinearMap) := by
  ext u : 1
  refine (smoothScalarToHs_denseRange q
    (by positivity : (0 : ℝ) ≤ ((k+2 : ℕ) : ℝ))).induction_on u
    (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)) ?_
  intro v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    scalarHsMetricEquiv_smoothScalarToHs, weightedPoissonHsOperator_smooth,
    referenceWeightedPoissonHsOperator_smooth]

/-- Coercivity gives bijectivity on every fixed reference metric's Sobolev
scale, preserving exactly two derivatives of gain. -/
theorem referenceWeightedPoissonHsOperator_bijective_of_coercive
    (q g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (k : ℕ)
    (hB : IsCoercive (weightedPoissonForm g (expNegDensity f))) :
    Function.Bijective (referenceWeightedPoissonHsOperator q g f k) := by
  rw [referenceWeightedPoissonHsOperator_conjugate]
  exact (scalarHsMetricEquiv g q k).bijective.comp
    ((weightedPoissonHsOperator_bijective_of_coercive g f k hB).comp
      (scalarHsMetricEquiv q g (k+2)).bijective)

end RicciFlow.Analysis
