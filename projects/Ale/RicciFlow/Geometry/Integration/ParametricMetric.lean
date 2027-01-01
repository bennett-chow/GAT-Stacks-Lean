/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.AreaFormula

/-! # Volume of a metric agreeing with a parametric pullback

The metric on the source may be a global extension of a pullback defined only
locally. Equality of the actual metric tensors on a measurable set identifies
its volume with the genuine parametric density integral on that set.
-/

noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- Equality with the actual pullback quadratic form gives the exact source
volume, without global injectivity or any chosen inverse branch. -/
theorem riemannianVolumeMeasure_eq_lintegral_paramDensity_of_metric_pullback
    (g : SmoothRiemannianMetric I M) (G : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (f : E → M) {S : Set E} (hS : MeasurableSet S)
    (hmetric : ∀ x ∈ S, ∀ v w : E,
      G.inner x v w = g.inner (f x) (mfderiv 𝓘(ℝ, E) I f x v)
        (mfderiv 𝓘(ℝ, E) I f x w)) :
    riemannianVolumeMeasure 𝓘(ℝ, E) E G S =
      ∫⁻ x in S, ENNReal.ofReal (paramDensity g f x) ∂modelHaar := by
  have hvol := riemannianVolumeMeasure_image_eq (I := 𝓘(ℝ, E)) (M := E) (f := id)
    G isOpen_univ hS (subset_univ S)
    (contMDiffOn_id (I := 𝓘(ℝ, E)) (n := 1)) (injOn_id (s := S))
  rw [image_id] at hvol
  rw [hvol]
  apply setLIntegral_congr_fun hS
  intro x hx
  apply congrArg ENNReal.ofReal
  apply congrArg Real.sqrt
  apply congrArg Matrix.det
  ext i j
  simp only [paramGramMatrix_apply, mfderiv_id]
  exact hmetric x hx _ _

end DifferentialGeometry.Integral.Measure
