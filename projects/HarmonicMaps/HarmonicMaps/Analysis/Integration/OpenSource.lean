/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Analysis.Integration.Measure.OpenSubtype
import Mathlib.MeasureTheory.Integral.Bochner.Basic


/-!
# Integration over original ambient sets inside an open source

The existing mapped-volume identity gives exact Bochner integral transport.
The function need not be continuous or integrable for the equality of the
canonical totalized integrals.
-/
noncomputable section
open Manifold Set MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Integral.Measure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- The restricted metric integral over an ambient measurable set is exactly
its original metric-volume integral. -/
theorem setIntegral_restrictOpen {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    {A : Set M} (hA : MeasurableSet A) (hAU : A ⊆ U) (f : M → F) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    (∫ x : U in (Subtype.val : U → M) ⁻¹' A, f (x : M)
      ∂riemannianVolumeMeasure I U (g.restrictOpen U)) =
      ∫ x in A, f x ∂riemannianVolumeMeasure I M g := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  have hval : MeasurableEmbedding (Subtype.val : U → M) :=
    U.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel U)
  have h := hval.integral_map (μ :=
    (riemannianVolumeMeasure I U (g.restrictOpen U)).restrict (Subtype.val ⁻¹' A)) f
  rw [← hval.restrict_map, map_riemannianVolumeMeasure_restrictOpen g U,
    Measure.restrict_restrict hA, inter_eq_left.mpr hAU] at h
  exact h.symm

/-- Integrability on an ambient measurable set is exactly integrability on
its preimage in the original open source, for the restricted metric volume. -/
theorem integrableOn_restrictOpen_iff {F : Type*} [NormedAddCommGroup F]
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    {A : Set M} (hA : MeasurableSet A) (hAU : A ⊆ U) (f : M → F) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    IntegrableOn (fun x : U => f x.val) ((Subtype.val : U → M) ⁻¹' A)
      (riemannianVolumeMeasure I U (g.restrictOpen U)) ↔
      IntegrableOn f A (riemannianVolumeMeasure I M g) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  have hval : MeasurableEmbedding (Subtype.val : U → M) :=
    U.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel U)
  have hh := hval.integrable_map_iff (μ :=
    (riemannianVolumeMeasure I U (g.restrictOpen U)).restrict (Subtype.val ⁻¹' A)) (g := f)
  rw [← hval.restrict_map, map_riemannianVolumeMeasure_restrictOpen g U,
    Measure.restrict_restrict hA, inter_eq_left.mpr hAU] at hh
  exact hh.symm


end DifferentialGeometry.Integral.Measure
end
