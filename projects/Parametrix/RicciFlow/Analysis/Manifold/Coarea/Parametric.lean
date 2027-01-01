/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.AdaptedDensity
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import DifferentialGeometry.Geometry.Metric.Evaluation

/-! # Actual Riemannian coarea on a scalar-adapted parametrization -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology ENNReal
namespace RicciFlow.Analysis.Manifold.Coarea
open RicciFlow.Analysis.Integration.Measure
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The norm of the actual metric gradient of a smooth scalar function is continuous. -/
theorem continuous_metricGradientNorm (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    Continuous (fun x => Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x))) := by
  let X : ContMDiffSection I (EuclideanSpace ℝ (Fin (n + 1))) ∞
      (TangentSpace I : M → Type _) := ⟨gradientFun g f, gradientFun_smooth g hf⟩
  exact Real.continuous_sqrt.comp (Geometry.Metric.contMDiff_metric_inner g X X).continuous

/-- Continuity of the actual tangential density follows from the exact coarea
density law, with no added regularity hypothesis on a density witness. -/
theorem continuousOn_tangentialParametricDensity
    (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))))
    {ψ : EuclideanSpace ℝ (Fin (n + 1)) → M}
    (hψ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ∞ ψ U)
    (himm : ∀ y ∈ U, Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ψ y))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hcoord : ∀ y ∈ U, f (ψ y) = y 0) :
    ContinuousOn (tangentialParametricDensity g ψ) U := by
  have hc := (continuousOn_immersionDensity g U ψ hψ himm).mul
    ((continuous_metricGradientNorm g hf).comp_continuousOn hψ.continuousOn)
  apply hc.congr
  intro y hy
  exact (immersionDensity_mul_gradient_eq_tangential g U hψ hcoord hy
    (hf.mdifferentiable (by simp) (ψ y)) (himm y hy)).symm

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (d : ℕ) : MeasurableSpace (EuclideanSpace ℝ (Fin d)) := borel _
private local instance (d : ℕ) : BorelSpace (EuclideanSpace ℝ (Fin d)) := ⟨rfl⟩

private theorem measurable_density_indicator
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))))
    {ψ : EuclideanSpace ℝ (Fin (n + 1)) → M} (hψ : ContinuousOn ψ U)
    {D : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD : ContinuousOn D U)
    {w : M → ℝ≥0∞} (hw : Measurable w) :
    Measurable ((U : Set _).indicator (fun y => ENNReal.ofReal (D y) * w (ψ y))) := by
  classical
  by_cases hU : (U : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty
  · obtain ⟨y₀, _⟩ := hU
    have hp := hψ.measurable_piecewise (g := fun _ => ψ y₀) continuousOn_const
      U.isOpen.measurableSet
    have hd := (ENNReal.continuous_ofReal.comp_continuousOn hD).measurable_piecewise
      (g := fun _ => 0) continuousOn_const U.isOpen.measurableSet
    convert hd.mul (hw.comp hp) using 1
    funext y
    by_cases hy : y ∈ U <;> simp [hy]
  · rw [Set.not_nonempty_iff_eq_empty.mp hU]
    simpa only [Set.indicator_empty] using (measurable_const : Measurable (fun _ => (0 : ℝ≥0∞)))

/-- The level-area integral in an actual adapted parametrization is measurable
as a function of the level, including when its value is infinite. -/
theorem measurable_level_integral_parametrization [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))))
    {ψ : EuclideanSpace ℝ (Fin (n + 1)) → M}
    (hψ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ∞ ψ U)
    (hemb : Topology.IsEmbedding (fun y : U => ψ y))
    (himm : ∀ y ∈ U, Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ψ y))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hcoord : ∀ y ∈ U, f (ψ y) = y 0) {w : M → ℝ≥0∞} (hw : Measurable w) :
    Measurable (fun s : ℝ => ∫⁻ x in (ψ '' (U : Set _)) ∩ {x | f x = s}, w x
      ∂riemannianHausdorffMeasure g n) := by
  have hD := continuousOn_tangentialParametricDensity g U hψ himm hf hcoord
  have hm := measurable_density_indicator U hψ.continuousOn hD hw
  have hp := hm.comp (continuous_euclideanSlice_uncurry n).measurable
  have hl := Measurable.lintegral_prod_right
    (f := fun s z => (U : Set _).indicator
      (fun y => ENNReal.ofReal (tangentialParametricDensity g ψ y) * w (ψ y))
        (euclideanSlice s z)) (ν := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hp
  convert hl using 1
  funext s
  have he := lintegral_level_eq_sliceDensity g U hψ hemb himm f hcoord s w
  rw [he, ← lintegral_indicator (sliceDomain U s).isOpen.measurableSet]
  apply lintegral_congr
  intro z
  by_cases hz : euclideanSlice s z ∈ U <;> simp [sliceDomain, hz, tangentialParametricDensity]

/-- Riemannian coarea on the image of an actual scalar-adapted embedding.
The measures are the actual Riemannian volume and normalized ambient level area;
weights are arbitrary measurable nonnegative functions and may have infinite integral. -/
theorem lintegral_coarea_parametrization [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))))
    {ψ : EuclideanSpace ℝ (Fin (n + 1)) → M}
    (hψ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ∞ ψ U)
    (hemb : Topology.IsEmbedding (fun y : U => ψ y))
    (himm : ∀ y ∈ U, Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ψ y))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hcoord : ∀ y ∈ U, f (ψ y) = y 0) {w : M → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ x in ψ '' (U : Set _), ENNReal.ofReal
      (Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x))) * w x
      ∂riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫⁻ s : ℝ, ∫⁻ x in (ψ '' (U : Set _)) ∩ {x | f x = s}, w x
        ∂riemannianHausdorffMeasure g n := by
  rw [riemannianVolumeMeasure_eq_riemannianHausdorffMeasure,
    lintegral_hausdorff_image_eq_immersionDensity g U ψ hψ hemb himm]
  have hD := continuousOn_tangentialParametricDensity g U hψ himm hf hcoord
  have hm := measurable_density_indicator U hψ.continuousOn hD hw
  calc
    (∫⁻ y in U, ENNReal.ofReal (immersionDensity g ψ y) *
        (ENNReal.ofReal (Real.sqrt (g.inner (ψ y) (gradientFun g f (ψ y))
          (gradientFun g f (ψ y)))) * w (ψ y))) =
        ∫⁻ y in U, ENNReal.ofReal (tangentialParametricDensity g ψ y) * w (ψ y) := by
      apply setLIntegral_congr_fun U.isOpen.measurableSet
      intro y hy
      dsimp only
      rw [← mul_assoc, ← ENNReal.ofReal_mul (show 0 ≤ immersionDensity g ψ y from
        Real.sqrt_nonneg _), immersionDensity_mul_gradient_eq_tangential g U hψ hcoord hy
          (hf.mdifferentiable (by simp) (ψ y)) (himm y hy)]
    _ = ∫⁻ s : ℝ, ∫⁻ z in sliceDomain U s,
        ENNReal.ofReal (tangentialParametricDensity g ψ (euclideanSlice s z)) *
          w (ψ (euclideanSlice s z)) := by
      rw [← lintegral_indicator U.isOpen.measurableSet, lintegral_eq_euclideanSlice hm]
      apply lintegral_congr
      intro s
      rw [← lintegral_indicator (sliceDomain U s).isOpen.measurableSet]
      apply lintegral_congr
      intro z
      by_cases hz : euclideanSlice s z ∈ U <;> simp [sliceDomain, hz]
    _ = _ := by
      apply lintegral_congr
      intro s
      exact (lintegral_level_eq_sliceDensity g U hψ hemb himm f hcoord s w).symm

end RicciFlow.Analysis.Manifold.Coarea
