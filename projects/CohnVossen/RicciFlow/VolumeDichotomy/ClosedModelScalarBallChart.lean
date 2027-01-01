/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SpatialNoncollapseFromCharts

/-! # Per-ball source volume suffices for the closed-model chart route

Unlike the earlier all-scale source noncollapse interface, this adapter needs
only the one smaller source ball used by the chosen chart. Thus a finite
source past-time interval suffices separately for each target ball.
-/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {J : ModelWithCorners ℝ F H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T3Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] [SigmaCompactSpace N] in
/-- First exit transfers the chart's scalar bound to the entire smaller
source ball, not merely to points known a priori to lie in the chart image. -/
theorem SpatialScalarComparisonChart.source_ball_scalar_bound
    {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric J N}
    {p : M} {r : ℝ} (c : SpatialScalarComparisonChart g h p r) (hr : 0 < r) :
    ∀ y ∈ riemannianBallOf h (c.map p) (r / 4), metricScalarAt h y ≤ ((r / 4)⁻¹) ^ 2 := by
  have hcap : riemannianBallOf h (c.map p) (r / 4) ⊆
      (c.map : M → N) '' riemannianClosedBallOf g p (3 * r / 4) := by
    apply PartialDiffeomorph.riemannianBallOf_subset_image_of_metric_lower g h c.map
      (by norm_num : (0:ℝ) ≤ 2) c.compact_ball c.source (fun z hz v => (c.metric z hz v).1)
      (r := r / 8)
    · change riemannianEDistOf g p p < ENNReal.ofReal (r / 8)
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    · linarith
  intro y hy
  obtain ⟨z,hz,rfl⟩ := hcap hy
  exact c.scalar z hz

/-- Transfer just the one smaller source-ball estimate. No all-scale source
noncollapse is assumed, and the chart and estimate share their actual center. -/
theorem SpatialScalarComparisonChart.volume_lower
    {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric J N}
    {p : M} {r κ : ℝ} (c : SpatialScalarComparisonChart g h p r) (hr : 0 < r)
    (hdim : Module.finrank ℝ F = Module.finrank ℝ E)
    (hvolume : ENNReal.ofReal (κ * (r / 4) ^ Module.finrank ℝ F) ≤
      riemannianVolumeMeasure J N h (riemannianBallOf h (c.map p) (r / 4))) :
    ENNReal.ofReal ((κ / 8 ^ Module.finrank ℝ E) * r ^ Module.finrank ℝ E) ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g p r) := by
  let A := riemannianClosedBallOf g p (3 * r / 4)
  have hcap : riemannianBallOf h (c.map p) (r / 4) ⊆ (c.map : M → N) '' A := by
    apply PartialDiffeomorph.riemannianBallOf_subset_image_of_metric_lower g h c.map
      (by norm_num : (0:ℝ) ≤ 2) c.compact_ball c.source (fun z hz v => (c.metric z hz v).1)
      (r := r / 8)
    · change riemannianEDistOf g p p < ENNReal.ofReal (r / 8)
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    · linarith
  have hvol := spatial_volume_image_le_of_metric_upper_cross g h c.map
    c.compact_ball.isClosed.measurableSet c.source (by norm_num : (0:ℝ) < 4)
    (fun z hz v => (c.metric z hz v).2)
  have hA : A ⊆ riemannianBallOf g p r := fun _ hz =>
    hz.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith))
  have hraw := hvolume.trans ((measure_mono hcap).trans
    (hvol.trans (mul_le_mul_right (measure_mono hA) _)))
  rw [hdim] at hraw
  let d := Module.finrank ℝ E
  have hpow : 0 < (2:ℝ) ^ d := pow_pos (by norm_num) _
  have hfactor : Real.sqrt ((4:ℝ) ^ d) = 2 ^ d := by
    have heq : (4:ℝ) ^ d = (2 ^ d) ^ 2 := by rw [pow_two,← mul_pow]; norm_num
    rw [heq,Real.sqrt_sq hpow.le]
  apply (ENNReal.mul_le_mul_iff_right
    (ne_of_gt (ENNReal.ofReal_pos.mpr hpow)) ENNReal.ofReal_ne_top).mp
  calc
    ENNReal.ofReal ((2:ℝ) ^ d) * ENNReal.ofReal ((κ / 8 ^ d) * r ^ d) =
        ENNReal.ofReal (κ * (r / 4) ^ d) := by
      rw [← ENNReal.ofReal_mul hpow.le]
      congr 1
      have heq : (8:ℝ) ^ d = (2:ℝ) ^ d * (4:ℝ) ^ d := by rw [← mul_pow]; norm_num
      rw [heq,div_pow]
      field_simp
    _ ≤ ENNReal.ofReal ((2:ℝ) ^ d) *
        riemannianVolumeMeasure I M g (riemannianBallOf g p r) := by
      simpa only [d,hfactor] using hraw

/-- The selected source index can depend on the target ball. Its volume bound
is required only at that chart's image center and radius `r / 4`. -/
theorem scalarBallNoncollapse_of_per_ball_source_volume
    (g : SmoothRiemannianMetric I M) (h : ℕ → SmoothRiemannianMetric J N) {κ : ℝ}
    (hdim : Module.finrank ℝ F = Module.finrank ℝ E)
    (hcharts : ∀ p r, 0 < r →
      (∀ z ∈ riemannianBallOf g p r, metricScalarAt g z ≤ (r⁻¹) ^ 2) →
      ∃ i, ∃ c : SpatialScalarComparisonChart g (h i) p r,
        ENNReal.ofReal (κ * (r / 4) ^ Module.finrank ℝ F) ≤
          riemannianVolumeMeasure J N (h i) (riemannianBallOf (h i) (c.map p) (r / 4))) :
    ScalarBallNoncollapse g (κ / 8 ^ Module.finrank ℝ E) := by
  intro p r hr hR
  obtain ⟨i,c,hv⟩ := hcharts p r hr hR
  exact c.volume_lower hr hdim hv
end RicciFlow.VolumeDichotomy
