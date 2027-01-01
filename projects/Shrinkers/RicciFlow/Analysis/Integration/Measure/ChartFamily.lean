/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Chart.Integrability
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fubini and actual chart densities for a family of volume integrals

Joint integrability of the chart density times a scalar, extended by zero off the
chart target, yields almost-everywhere integrability against the actual canonical
Riemannian volume measures. Fubini identifies the iterated volume integral with the
product-space chart integral. No time regularity is inferred or required.

The parameter may be any space with an s-finite measure. Compact chart containment
is imposed separately on each spatial slice; a common compact support is not needed.
-/

set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology
namespace RicciFlow.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Transport a jointly integrable chart expression to iterated canonical volume
integrals, retaining the almost-everywhere nature of the slice assertion. -/
theorem integral_family_eq_chartDensity
    {T : Type*} [MeasurableSpace T] (μ : Measure T) [SFinite μ]
    (g : T → SmoothRiemannianMetric I M) (a : M) (f : T → M → ℝ)
    (hfc : ∀ t, HasCompactSupport (f t))
    (hfs : ∀ t, tsupport (f t) ⊆ (extChartAt I a).source)
    (hF : Integrable (fun p : T × E => (extChartAt I a).target.indicator
      (fun y => chartDensity (g p.1) a ((extChartAt I a).symm y) *
        f p.1 ((extChartAt I a).symm y)) p.2) (μ.prod (modelHaar (E := E)))) :
    (∀ᵐ t ∂μ, Integrable (f t) (riemannianVolumeMeasure (I := I) (M := M) (g t))) ∧
    Integrable (fun t => ∫ x, f t x ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) μ ∧
    (∫ t, ∫ x, f t x ∂riemannianVolumeMeasure (I := I) (M := M) (g t) ∂μ) =
      ∫ p : T × E, (extChartAt I a).target.indicator
        (fun y => chartDensity (g p.1) a ((extChartAt I a).symm y) *
          f p.1 ((extChartAt I a).symm y)) p.2 ∂(μ.prod (modelHaar (E := E))) := by
  let F : T × E → ℝ := fun p => (extChartAt I a).target.indicator
    (fun y => chartDensity (g p.1) a ((extChartAt I a).symm y) *
      f p.1 ((extChartAt I a).symm y)) p.2
  have hT := measurableSet_extChartAt_target (I := I) a
  have hs := hF.prod_right_ae
  have hc : ∀ᵐ t ∂μ, Integrable (f t) (chartLocalMeasure (g t) a) := by
    filter_upwards [hs] with t ht
    apply (integrable_chartLocalMeasure_iff (g t) a).mpr
    simpa only [smul_eq_mul, IntegrableOn] using (integrable_indicator_iff hT).mp ht
  have hi : (fun t => ∫ x, f t x ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) =ᵐ[μ]
      (fun t => ∫ y, F (t, y) ∂modelHaar) := by
    filter_upwards [hc] with t ht
    rw [integral_riemannianVolumeMeasure_eq_chartDensity_of_tsupport_subset
      (g t) a (hfc t) (by simpa only [extChartAt_source] using hfs t) ht.aestronglyMeasurable]
    exact (integral_indicator hT).symm
  refine ⟨?_, hF.integral_prod_left.congr hi.symm, ?_⟩
  · filter_upwards [hc] with t ht
    exact (integrable_riemannianVolumeMeasure_iff_chartLocalMeasure_of_tsupport_subset
      (g t) a (hfc t) (hfs t)).mpr ht
  · exact (integral_congr_ae hi).trans (integral_prod F hF).symm

end RicciFlow.Analysis
