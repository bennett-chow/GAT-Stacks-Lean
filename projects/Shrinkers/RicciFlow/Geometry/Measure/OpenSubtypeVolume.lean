/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Measure.OpenSubtypeVolume

/-! # Weighted Riemannian volume under an open inclusion -/

set_option autoImplicit false
noncomputable section
open Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Measure
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Geometry.Measure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Pushing the actual restricted metric volume with any density gives the
restriction of the original weighted volume. No density measurability is required. -/
theorem riemannianVolumeMeasure_map_withDensity_restrictOpen
    [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    [SigmaCompactSpace U] (ρ : M → ℝ≥0∞) :
    Measure.map (Subtype.val : U → M)
      ((riemannianVolumeMeasure I U (g.restrictOpen U)).withDensity (fun x => ρ x)) =
      ((riemannianVolumeMeasure I M g).withDensity ρ).restrict (U : Set M) := by
  have hv : MeasurableEmbedding (Subtype.val : U → M) :=
    U.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel U)
  ext A hA
  rw [Measure.map_apply hv.measurable hA, withDensity_apply _ (hv.measurable hA),
    Measure.restrict_apply hA, withDensity_apply _ (hA.inter U.isOpen.measurableSet)]
  have hh := setLIntegral_restrictOpen g U (hA.inter U.isOpen.measurableSet)
    inter_subset_right ρ
  have he : (Subtype.val : U → M) ⁻¹' (A ∩ (U : Set M)) = Subtype.val ⁻¹' A := by
    ext x
    exact ⟨fun h => h.1, fun h => ⟨h, x.property⟩⟩
  rw [he] at hh
  exact hh

end RicciFlow.Geometry.Measure
