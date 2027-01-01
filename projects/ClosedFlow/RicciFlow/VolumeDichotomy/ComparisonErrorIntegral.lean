/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.KernelPullbackDensity
import DifferentialGeometry.Analysis.Integration.Measure.PullbackPartial

/-! # Exact transfer of actual kernel-weighted compact errors

The comparison metric is the genuine source pullback on an open neighborhood
of the compact error support. The source kernel density is finite. Native
Riemannian change of variables derives the formula relative to any fixed model
reference volume; no measure identity is an input.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace H N] [IsManifold I ∞ M] [IsManifold I ∞ N]
  [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- Exact transfer of a nonnegative error supported in the compact comparison
image, including the actual finite source kernel and volume Jacobian. -/
theorem compact_kernel_error_lintegral_eq
    (Φ : PartialDiffeomorph I I M N ∞)
    (q G : SmoothRiemannianMetric I M) (g : SmoothRiemannianMetric I N)
    (U : TopologicalSpace.Opens M) (hUs : (U : Set M) ⊆ Φ.source)
    (hmetric : ∀ x ∈ U, ∀ v w : TangentSpace I x,
      G.inner x v w = g.inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w))
    {C : Set M} (hC : MeasurableSet C) (hCU : C ⊆ U)
    (ρ : N → ℝ≥0) (hρ : Measurable ρ) (e : N → ℝ≥0∞)
    (hout : ∀ y, y ∉ Φ '' C → e y = 0) :
    ∫⁻ y, e y ∂(riemannianVolumeMeasure I N g).withDensity (fun y => (ρ y : ℝ≥0∞)) =
      ∫⁻ x in C, e (Φ x) * (ρ (Φ x) : ℝ≥0∞) *
        ENNReal.ofReal (riemannianVolumeDensity q G x) ∂riemannianVolumeMeasure I M q := by
  have hρe : Measurable (fun y => (ρ y : ℝ≥0∞)) := ENNReal.continuous_coe.measurable.comp hρ
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ hρe
    (Eventually.of_forall (fun y => ENNReal.coe_lt_top))]
  simp only [Pi.mul_apply]
  have hs : Function.support (fun y => (ρ y : ℝ≥0∞) * e y) ⊆ Φ '' C := by
    intro y hy
    by_contra h
    exact hy (by simp only [hout y h, mul_zero])
  rw [← setLIntegral_eq_of_support_subset hs,
    setLIntegral_image_partialDiffeomorph Φ G g U hUs hmetric hC hCU]
  have hJ : Measurable (fun x => ENNReal.ofReal (riemannianVolumeDensity q G x)) :=
    ENNReal.measurable_ofReal.comp (riemannianVolumeDensity_contMDiff q G).continuous.measurable
  rw [riemannianVolumeMeasure_eq_withDensity q G, restrict_withDensity hC,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hJ
      (Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))]
  apply lintegral_congr
  intro x
  simp only [Pi.mul_apply]
  ring

end RicciFlow.VolumeDichotomy
