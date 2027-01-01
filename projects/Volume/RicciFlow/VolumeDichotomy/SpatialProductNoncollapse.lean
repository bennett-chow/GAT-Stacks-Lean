/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SpatialScalarNoncollapse
import DifferentialGeometry.Geometry.Curvature.Product
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SurfaceProductVolume

/-! # Spatial scalar noncollapse descends through an actual product line

The volume and distance comparisons are genuine arbitrary-dimensional product
statements from the pin; their historical surface-specific names do not restrict
the base dimension. This applies in particular from dimension four to three.
-/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- All-scale scalar noncollapse of an actual product with a Euclidean line
implies all-scale scalar noncollapse of the base with constant κ/2. -/
theorem spatialScalarNoncollapse_of_product_real
    (g : SmoothRiemannianMetric I M) {κ : ℝ}
    (hnc : SpatialScalarNoncollapse (E := E × ℝ) (I := I.prod 𝓘(ℝ, ℝ))
      (M := M × ℝ) (g.prod (euclideanMetric (E := ℝ))) κ) :
    SpatialScalarNoncollapse g (κ/2) := by
  intro p r hr hscalar
  let gP := g.prod (euclideanMetric (E := ℝ))
  have hprod (z : M × ℝ) (v w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) z) :
      gP.inner z v w = g.inner z.1 v.1 w.1 + v.2 * w.2 := by
    have he := euclideanMetric_inner (E := ℝ) z.2
      (show ℝ from v.2) (show ℝ from w.2)
    have hr : inner ℝ (show ℝ from v.2) (show ℝ from w.2) = v.2 * w.2 := by
      simpa only [mul_comm] using Real.inner_apply (show ℝ from v.2) (show ℝ from w.2)
    exact (SmoothRiemannianMetric.prod_inner g (euclideanMetric (E := ℝ)) z v w).trans
      (congrArg (fun a : ℝ => g.inner z.1 (show E from v.1) (show E from w.1) + a)
        (he.trans hr))
  have hlow := hnc (p,0) r hr (by
    intro z hz
    have hbase := lt_of_le_of_lt (surfaceProduct_fst_edist_le g gP hprod (p,0) z) hz
    change metricScalarAt gP z ≤ _
    dsimp only [gP]
    rw [metricScalarAt_productMetric,
      metricScalarAt_eq_zero_of_finrank_le_one (euclideanMetric (E := ℝ)) (by simp),add_zero]
    exact hscalar z.1 hbase)
  have hvol := surfaceProduct_ball_volume_le g gP hprod p r hr
  have htotal := hlow.trans hvol
  have hdim : Module.finrank ℝ (E × ℝ) = Module.finrank ℝ E + 1 := by
    simp only [Module.finrank_prod,Module.finrank_self]
  rw [hdim] at htotal
  have htwo : 0 < 2 * r := by positivity
  apply (ENNReal.mul_le_mul_iff_right
    (ne_of_gt (ENNReal.ofReal_pos.mpr htwo)) ENNReal.ofReal_ne_top).mp
  calc
    ENNReal.ofReal (2 * r) * ENNReal.ofReal ((κ/2) * r ^ Module.finrank ℝ E) =
        ENNReal.ofReal (κ * r ^ (Module.finrank ℝ E + 1)) := by
      rw [← ENNReal.ofReal_mul htwo.le]
      congr 1
      rw [pow_succ]
      ring
    _ ≤ ENNReal.ofReal (2 * r) *
        riemannianVolumeMeasure I M g (riemannianBallOf g p r) := htotal

end RicciFlow.VolumeDichotomy
