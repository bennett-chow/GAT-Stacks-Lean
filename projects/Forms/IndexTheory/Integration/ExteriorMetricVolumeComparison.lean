import IndexTheory.Geometry.ExteriorMetricEquivalence
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricComparison
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean
import DifferentialGeometry.Analysis.Integration.Measure.OpenSubtype

/-! # Actual exterior Riemannian measure comparison from coefficient decay -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Topology Manifold ContDiff ENNReal
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens E) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens E) : BorelSpace U := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens E) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ,E) U.isOpen)

private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- The actual Riemannian measure is bounded on every sufficiently late tail
by the flat restricted metric measure, with the dimensionally correct constant.
The metric comparison is derived from the zeroth coefficient decay. -/
theorem exists_late_volumeMeasure_comparison_of_coefficient_decay
    (U : TopologicalSpace.Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ,E) U)
    {C τ R₀ : ℝ} (hτ : 0 < τ)
    (hdecay : ∀ x : U, R₀ ≤ ‖(x : E)‖ →
      ‖metricCoefficientsOnOpen U g x - (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ)‖ ≤
        C * ‖(x : E)‖ ^ (-τ)) :
    ∃ R₁ : ℝ, R₀ ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R →
      (riemannianVolumeMeasure (I := 𝓘(ℝ,E)) (M := U) g).restrict {x : U | R < ‖(x : E)‖} ≤
        ENNReal.ofReal (Real.sqrt (2 ^ Module.finrank ℝ E)) •
          (riemannianVolumeMeasure (I := 𝓘(ℝ,E)) (M := U) ((euclideanMetric (E := E)).restrictOpen U)).restrict
            {x : U | R < ‖(x : E)‖} := by
  obtain ⟨R₁,hR₁,hbound⟩ := exists_late_metric_inner_bounds_of_coefficient_decay U g hτ hdecay
  refine ⟨R₁,hR₁,fun R hR => ?_⟩
  apply volumeMeasure_restrict_le ((euclideanMetric (E := E)).restrictOpen U) g
    (by norm_num : (0:ℝ)<2)
    ((isOpen_lt continuous_const continuous_subtype_val.norm).measurableSet)
  intro x hx
  change ∀ v : E, g.inner x v v ≤ 2 * ((euclideanMetric (E := E)).restrictOpen U).inner x v v
  intro v
  have h := (hbound x (hR.trans hx.le) v).2
  have he : ((euclideanMetric (E := E)).restrictOpen U).inner x v v = ‖v‖ ^ 2 := by
    change @inner ℝ E inferInstance v v = ‖v‖ ^ 2
    exact real_inner_self_eq_norm_sq v
  exact h.trans_eq (congrArg (fun t : ℝ => 2*t) he.symm)

end IndexTheory
