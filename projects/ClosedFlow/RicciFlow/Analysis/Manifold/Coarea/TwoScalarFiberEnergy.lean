/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.TwoScalarFixedLevel

/-! # Reciprocal-Gram energy in the actual induced fiber volume

The scalar coarea output on a fixed first level is exactly the ordinary
Riemannian-volume energy on the iterated actual regular fiber. No density or
measure comparison is assumed. Arbitrary nonnegative weights are permitted.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Integration.Measure
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Manifold.Coarea
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 2))) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance {X : Type*} [TopologicalSpace X] (h : X → ℝ) (t : ℝ) :
    MeasurableSpace {x : X // h x = t} := borel _
private local instance {X : Type*} [TopologicalSpace X] (h : X → ℝ) (t : ℝ) :
    BorelSpace {x : X // h x = t} := ⟨rfl⟩

/-- Exact energy identity on the actual regular second level, with its
induced smooth metric and ordinary Riemannian volume. Measurability of the
weight is unnecessary because the level inclusion is a measurable embedding. -/
theorem lintegral_two_scalar_fiber_volume_eq_gram_energy
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (s : ℝ) (hreg : ∀ x, f x = s → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) (t : ℝ)
    (hreg₂ :
      let _ := regularLevelChartedSpace hf s hreg
      let _ := regularLevelIsManifold hf s hreg
      ∀ x : {x : M // f x = s}, h x.1 = t →
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, ℝ)
          (h ∘ Subtype.val) x ≠ 0)
    (w : M → ℝ≥0∞) :
    let _ := regularLevelChartedSpace hf s hreg
    let _ := regularLevelIsManifold hf s hreg
    let _ : CompactSpace {x : M // f x = s} :=
      isCompact_iff_compactSpace.mp (isClosed_eq hf.continuous continuous_const).isCompact
    let gL := regularLevelMetric g hf s hreg
    let hhL := hh.comp (contMDiff_regularLevelInclusion hf s hreg)
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin n))
        {x : {x : M // f x = s} // h x.1 = t} := regularLevelChartedSpace hhL t hreg₂
    let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        {x : {x : M // f x = s} // h x.1 = t} := regularLevelIsManifold hhL t hreg₂
    let _ : CompactSpace {x : {x : M // f x = s} // h x.1 = t} :=
      isCompact_iff_compactSpace.mp
        (isClosed_eq (hh.continuous.comp continuous_subtype_val) continuous_const).isCompact
    let gFiber := regularLevelMetric gL hhL t hreg₂
    (∫⁻ x : {x : {x : M // f x = s} // h x.1 = t},
      w x.1.1 / ENNReal.ofReal (Real.sqrt (spatialTwoScalarGram g f h x.1.1).det)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
          (M := {x : {x : M // f x = s} // h x.1 = t}) gFiber) =
      ∫⁻ x in {x : {x : M // f x = s} | h x.1 = t},
        w x.1 / ENNReal.ofReal (Real.sqrt (spatialTwoScalarGram g f h x.1).det)
          ∂riemannianHausdorffMeasure gL n := by
  let _ := regularLevelChartedSpace hf s hreg
  let _ := regularLevelIsManifold hf s hreg
  let : CompactSpace {x : M // f x = s} :=
    isCompact_iff_compactSpace.mp (isClosed_eq hf.continuous continuous_const).isCompact
  let gL := regularLevelMetric g hf s hreg
  let hhL := hh.comp (contMDiff_regularLevelInclusion hf s hreg)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n))
      {x : {x : M // f x = s} // h x.1 = t} := regularLevelChartedSpace hhL t hreg₂
  let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      {x : {x : M // f x = s} // h x.1 = t} := regularLevelIsManifold hhL t hreg₂
  let _ : CompactSpace {x : {x : M // f x = s} // h x.1 = t} :=
    isCompact_iff_compactSpace.mp
      (isClosed_eq (hh.continuous.comp continuous_subtype_val) continuous_const).isCompact
  let gFiber := regularLevelMetric gL hhL t hreg₂
  let W : {x : M // f x = s} → ℝ≥0∞ := fun x =>
    w x.1 / ENNReal.ofReal (Real.sqrt (spatialTwoScalarGram g f h x.1).det)
  have hmap := map_regularLevel_volume_eq_hausdorff gL hhL t hreg₂
  have hclosed : IsClosed {x : {x : M // f x = s} | h x.1 = t} :=
    isClosed_eq (hh.continuous.comp continuous_subtype_val) continuous_const
  have heClosed : Topology.IsClosedEmbedding
      (Subtype.val : {x : {x : M // f x = s} // h x.1 = t} → {x : M // f x = s}) :=
    hclosed.isClosedEmbedding_subtypeVal
  have he : MeasurableEmbedding
      (Subtype.val : {x : {x : M // f x = s} // h x.1 = t} → {x : M // f x = s}) :=
    heClosed.measurableEmbedding
  exact (he.lintegral_map (μ := riemannianVolumeMeasure
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
    (M := {x : {x : M // f x = s} // h x.1 = t}) gFiber) W).symm.trans
      (congrArg (fun μ : Measure {x : M // f x = s} => ∫⁻ x, W x ∂μ) hmap)

end RicciFlow.Analysis.Manifold.Coarea
