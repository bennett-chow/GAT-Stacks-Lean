/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityIntegrability
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityContinuity

/-! # Support-local comparison of actual Riemannian integrals -/
noncomputable section
open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Integration.Measure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A metric comparison is required only where the test is nonzero. An actual
integrable majorant gives integrability in the other volume as well as the
explicit integral bound. No ambient finite-volume assumption is used. -/
theorem integral_le_of_local_metric_comparison
    (g q : SmoothRiemannianMetric I M) {S : Set M} {C A : ℝ}
    (hC : 0 < C) (hA : 0 ≤ A)
    (hmetric : ∀ x ∈ S, ∀ v : TangentSpace I x,
      q.inner x v v ≤ C * g.inner x v v)
    {f h : M → ℝ} (hf : AEStronglyMeasurable f (riemannianVolumeMeasure I M g))
    (hf0 : ∀ x, 0 ≤ f x) (hh0 : ∀ x, 0 ≤ h x)
    (hfi : ∀ x, x ∉ S → f x = 0)
    (hbound : ∀ x ∈ S, f x ≤ A * h x)
    (hh : Integrable h (riemannianVolumeMeasure I M g)) :
    Integrable f (riemannianVolumeMeasure I M q) ∧
      (∫ x, f x ∂riemannianVolumeMeasure I M q) ≤
        Real.sqrt (C ^ Module.finrank ℝ E) * A *
          (∫ x, h x ∂riemannianVolumeMeasure I M g) := by
  let V := Real.sqrt (C ^ Module.finrank ℝ E)
  let ρ := riemannianVolumeDensity g q
  have hρ : Continuous ρ := (riemannianVolumeDensity_contMDiff g q).continuous
  have hm : AEStronglyMeasurable (fun x => ρ x * f x)
      (riemannianVolumeMeasure I M g) := hρ.aestronglyMeasurable.mul hf
  have hdom (x : M) : ρ x * f x ≤ (V * A) * h x := by
    by_cases hx : x ∈ S
    · have hv : ρ x ≤ V := riemannianVolumeDensity_le_of_inner_le g q hC x (hmetric x hx)
      calc
        _ ≤ V * (A * h x) := mul_le_mul hv (hbound x hx) (hf0 x) (Real.sqrt_nonneg _)
        _ = _ := by ring
    · rw [hfi x hx, mul_zero]
      exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hA) (hh0 x)
  have hi : Integrable (fun x => ρ x * f x) (riemannianVolumeMeasure I M g) :=
    (hh.const_mul (V * A)).mono' hm (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg (riemannianVolumeDensity_pos g q x).le (hf0 x))]
      exact hdom x)
  refine ⟨(integrable_riemannianVolumeMeasure_iff g q f).2 hi, ?_⟩
  rw [integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul g q f]
  calc
    _ ≤ ∫ x, (V * A) * h x ∂riemannianVolumeMeasure I M g :=
      integral_mono hi (hh.const_mul _) hdom
    _ = _ := integral_const_mul _ _

end RicciFlow.Analysis.Integration.Measure
