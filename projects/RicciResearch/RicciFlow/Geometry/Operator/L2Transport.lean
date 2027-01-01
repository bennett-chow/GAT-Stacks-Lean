/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.WeightedTransport
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Square-integrable tangent fields in the weighted continuity equation

Measurability is taken in the actual tangent-bundle topology. Square
integrability uses the Riemannian fiber metric and the specified measure.
The variational conclusions are invariant under almost-everywhere equality.
-/

noncomputable section
open Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace (TangentBundle I M) := borel (TangentBundle I M)
private local instance : BorelSpace (TangentBundle I M) := ⟨rfl⟩

/-- An intrinsic square-integrable tangent field, expressed on representatives.
The fiber norm is the given Riemannian metric, not a coordinate-space norm. -/
def IsSquareIntegrableTangentField (g : SmoothRiemannianMetric I M) (μ : Measure M)
    (Z : ∀ y : M, TangentSpace I y) : Prop :=
  AEMeasurable (fun y => (⟨y, Z y⟩ : TangentBundle I M)) μ ∧
    Integrable (fun y => g.inner y (Z y) (Z y)) μ

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- This intrinsic condition is exactly measurability of the section and L2
membership of its Riemannian fiber norm. -/
theorem squareIntegrableTangentField_iff_memLp (g : SmoothRiemannianMetric I M)
    (μ : Measure M) (Z : ∀ y : M, TangentSpace I y) :
    IsSquareIntegrableTangentField g μ Z ↔
      AEMeasurable (fun y => (⟨y, Z y⟩ : TangentBundle I M)) μ ∧
        MemLp (fun y => Real.sqrt (g.inner y (Z y) (Z y))) 2 μ := by
  have he : (fun y => Real.sqrt (g.inner y (Z y) (Z y)) ^ 2) =
      (fun y => g.inner y (Z y) (Z y)) := by
    funext y
    exact Real.sq_sqrt (metric_inner_self_nonneg g y _)
  constructor
  · intro hZ
    refine ⟨hZ.1, ?_⟩
    apply (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hZ.2.aestronglyMeasurable)).mpr
    rw [he]
    exact hZ.2
  · intro hZ
    exact ⟨hZ.1, by simpa only [he] using hZ.2.integrable_sq⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- Changing a representative on a null set does not change L2 membership. -/
theorem IsSquareIntegrableTangentField.congr (g : SmoothRiemannianMetric I M)
    (μ : Measure M) {Z Y : ∀ y : M, TangentSpace I y}
    (hZ : IsSquareIntegrableTangentField g μ Z) (he : ∀ᵐ y ∂μ, Z y = Y y) :
    IsSquareIntegrableTangentField g μ Y := by
  refine ⟨hZ.1.congr ?_, hZ.2.congr ?_⟩
  · filter_upwards [he] with y hy
    rw [hy]
  · filter_upwards [he] with y hy
    rw [hy]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- Evaluation of a smooth differential on a measurable tangent field is measurable. -/
theorem aestronglyMeasurable_smooth_differential (μ : Measure M)
    (Z : ∀ y : M, TangentSpace I y)
    (hZ : AEMeasurable (fun y => (⟨y, Z y⟩ : TangentBundle I M)) μ)
    (h : C^∞⟮I, M; ℝ⟯) :
    AEStronglyMeasurable (fun y => mfderiv I 𝓘(ℝ, ℝ) h y (Z y)) μ := by
  have hc : Continuous (fun p : TangentBundle I M => mfderiv I 𝓘(ℝ, ℝ) h p.proj p.2) :=
    continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.comp
      (h.contMDiff.continuous_tangentMap (by simp)))
  exact (hc.measurable.comp_aemeasurable hZ).aestronglyMeasurable

/-- Every square-integrable field has integrable pairings with smooth gradients.
This removes an extra integrability premise from the weak continuity equation. -/
theorem integrable_inner_grad_of_squareIntegrable (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (Z : ∀ y : M, TangentSpace I y)
    (hZ : IsSquareIntegrableTangentField g (weightedVolume g f) Z)
    (h : C^∞⟮I, M; ℝ⟯) :
    Integrable (fun y => g.inner y (gradFun g h y) (Z y)) (weightedVolume g f) := by
  have hm : AEStronglyMeasurable (fun y => g.inner y (gradFun g h y) (Z y))
      (weightedVolume g f) := by
    simpa only [inner_gradFun] using
      aestronglyMeasurable_smooth_differential (weightedVolume g f) Z hZ.1 h
  have hc := DifferentialGeometry.Analysis.Laplacian.continuous_inner_gradFun_self g h
  have hGG := hc.integrable_of_hasCompactSupport
    (μ := weightedVolume g f) (HasCompactSupport.of_compactSpace _)
  apply (hGG.add hZ.2).mono' hm
  filter_upwards [] with y
  have hp := metric_inner_self_nonneg g y (gradFun g h y + Z y)
  have hn := metric_inner_self_nonneg g y (gradFun g h y - Z y)
  have hG := metric_inner_self_nonneg g y (gradFun g h y)
  have hZZ := metric_inner_self_nonneg g y (Z y)
  simp only [map_add, add_apply, map_sub, sub_apply] at hp hn
  rw [g.symm y (Z y) (gradFun g h y)] at hp hn
  rw [Real.norm_eq_abs]
  simp only [Pi.add_apply]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A smooth gradient belongs to the intrinsic weighted L2 class. -/
theorem squareIntegrable_grad (g : SmoothRiemannianMetric I M)
    (f h : C^∞⟮I, M; ℝ⟯) :
    IsSquareIntegrableTangentField g (weightedVolume g f) (gradFun g h) := by
  constructor
  · exact (gradG g h).contMDiff.continuous.measurable.aemeasurable
  · have hc := DifferentialGeometry.Analysis.Laplacian.continuous_inner_gradFun_self g h
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The Poisson gradient minimizes energy over all intrinsic L2 weak velocities,
and equality holds exactly for the same field almost everywhere. -/
theorem weightedPoisson_L2_energy_minimizer (g : SmoothRiemannianMetric I M)
    (f φ : C^∞⟮I, M; ℝ⟯) (q : M → ℝ)
    (hφ : ∀ y, positiveWeightedLaplacian g f φ y = q y)
    (Z : ∀ y : M, TangentSpace I y)
    (hZ : IsSquareIntegrableTangentField g (weightedVolume g f) Z)
    (hweak : ∀ h : C^∞⟮I, M; ℝ⟯,
      (∫ y, g.inner y (gradFun g h y) (Z y) ∂weightedVolume g f) =
        ∫ y, h y * q y ∂weightedVolume g f) :
    (∫ y, g.inner y (gradFun g φ y) (gradFun g φ y) ∂weightedVolume g f) ≤
      (∫ y, g.inner y (Z y) (Z y) ∂weightedVolume g f) ∧
    ((∫ y, g.inner y (Z y) (Z y) ∂weightedVolume g f) =
      (∫ y, g.inner y (gradFun g φ y) (gradFun g φ y) ∂weightedVolume g f) ↔
        ∀ᵐ y ∂weightedVolume g f, Z y = gradFun g φ y) :=
  weightedPoisson_energy_minimizer g f φ q hφ Z hZ.2
    (fun h => ⟨integrable_inner_grad_of_squareIntegrable g f Z hZ h, hweak h⟩)

end RicciFlow.Geometry.Operator
