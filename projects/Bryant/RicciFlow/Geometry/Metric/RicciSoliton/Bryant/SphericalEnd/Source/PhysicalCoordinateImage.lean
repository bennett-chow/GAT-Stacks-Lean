/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalHeightImage
import DifferentialGeometry.Geometry.Operator.Gradient.LipschitzBound

/-! # Euclidean volume of the side-test image of exceptional physical points -/
noncomputable section
open Set MeasureTheory DifferentialGeometry Manifold
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Operator
open scoped ContDiff Manifold NNReal ENNReal
namespace BryantBlueprint.SphericalEnd

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- In product Lebesgue measure, a side-coordinate image costs at most a
fixed constant times the physical volume of the exceptional region. -/
theorem physical_coordinate_image_le_volume (g : SmoothRiemannianMetric I M)
    (Z : M → EuclideanSpace ℝ (Fin 3)) {K L : ℝ≥0}
    (hZ : ∀ p q, edist (Z p) (Z q) ≤ K * riemannianEDistOf g p q)
    (w : M → ℝ) (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w)
    (hL : ∀ p q, edist (w p) (w q) ≤ L * riemannianEDistOf g p q) {V : Set M}
    (hV : MeasurableSet V) (himg : MeasurableSet ((fun p => (Z p, w p)) '' V)) :
    (volume.prod volume) ((fun p => (Z p, w p)) '' V) ≤ (K : ℝ≥0∞)^3 *
      ((L : ℝ≥0∞) * riemannianVolumeMeasure (I := I) (M := M) g V) := by
  apply (physical_height_image_le_coarea g Z hZ w hw hV himg).trans
  gcongr
  rw [← setLIntegral_const]
  apply lintegral_mono
  intro x
  change ENNReal.ofReal _ ≤ (L : ℝ≥0∞)
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (grad_norm_le_lip_all g hL (x := x))

end BryantBlueprint.SphericalEnd
