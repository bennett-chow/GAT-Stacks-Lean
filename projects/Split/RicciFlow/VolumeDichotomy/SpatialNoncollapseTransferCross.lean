/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SpatialVolumeTransferCross
import RicciFlow.VolumeDichotomy.ScalarBlowupFlow
import DifferentialGeometry.Geometry.Metric.Comparison.IntrinsicBallImage

/-! # Source spatial noncollapse through an actual comparison chart

A fixed radius loss avoids any global Ricci lower bound on approximating
shrinker metrics. Scalar transfer and metric comparison are genuine pointwise
conditions on an actual compact ball and actual chart differential.
-/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T3Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- Actual first exit and volume naturality transfer the source noncollapse
lower bound to a target ball, with an explicit fixed radius and metric loss. -/
theorem spatial_noncollapse_lower_from_comparison_chart_cross
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (Φ : PartialDiffeomorph I J M N ∞) (p : M) {r κ : ℝ} (hr : 0 < r)
    (hnc : ScalarBallNoncollapse h κ) (hdim : Module.finrank ℝ F = Module.finrank ℝ E)
    (hcpt : IsCompact (riemannianClosedBallOf g p (3 * r / 4)))
    (hsource : riemannianClosedBallOf g p (3 * r / 4) ⊆ Φ.source)
    (hmetric : ∀ z ∈ riemannianClosedBallOf g p (3 * r / 4), ∀ v : TangentSpace I z,
      g.inner z v v ≤ 2 ^ 2 * h.inner (Φ z)
        (mfderiv I J (Φ : M → N) z v) (mfderiv I J (Φ : M → N) z v) ∧
      h.inner (Φ z) (mfderiv I J (Φ : M → N) z v)
        (mfderiv I J (Φ : M → N) z v) ≤ 4 * g.inner z v v)
    (hscalar : ∀ z ∈ riemannianClosedBallOf g p (3 * r / 4),
      metricScalarAt h (Φ z) ≤ ((r/4)⁻¹)^2) :
    ENNReal.ofReal (κ * (r/4) ^ Module.finrank ℝ E) ≤
      ENNReal.ofReal (Real.sqrt (4 ^ Module.finrank ℝ E)) *
        riemannianVolumeMeasure I M g (riemannianBallOf g p r) := by
  let A := riemannianClosedBallOf g p (3 * r / 4)
  have hcap : riemannianBallOf h (Φ p) (r/4) ⊆ (Φ : M → N) '' A := by
    apply PartialDiffeomorph.riemannianBallOf_subset_image_of_metric_lower g h Φ
      (by norm_num : (0:ℝ) ≤ 2) hcpt hsource (fun z hz v => (hmetric z hz v).1)
      (r := r/8)
    · change riemannianEDistOf g p p < ENNReal.ofReal (r/8)
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    · linarith
  have hlow := hnc (Φ p) (r/4) (by linarith) (by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := hcap hy
    exact hscalar z hz)
  rw [hdim] at hlow
  have hvol := spatial_volume_image_le_of_metric_upper_cross g h Φ hcpt.isClosed.measurableSet
    hsource (by norm_num : (0:ℝ) < 4) (fun z hz v => (hmetric z hz v).2)
  have hA : A ⊆ riemannianBallOf g p r := by
    intro z hz
    exact hz.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith))
  exact hlow.trans ((measure_mono hcap).trans (hvol.trans
    (mul_le_mul_right (measure_mono hA) _)))


/-- The preceding genuine geometric transfer gives a fixed positive
noncollapse constant, with the dimension loss displayed explicitly. -/
theorem spatial_noncollapse_lower_with_radius_loss_cross
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (Φ : PartialDiffeomorph I J M N ∞) (p : M) {r κ : ℝ} (hr : 0 < r)
    (hnc : ScalarBallNoncollapse h κ) (hdim : Module.finrank ℝ F = Module.finrank ℝ E)
    (hcpt : IsCompact (riemannianClosedBallOf g p (3 * r / 4)))
    (hsource : riemannianClosedBallOf g p (3 * r / 4) ⊆ Φ.source)
    (hmetric : ∀ z ∈ riemannianClosedBallOf g p (3 * r / 4), ∀ v : TangentSpace I z,
      g.inner z v v ≤ 2 ^ 2 * h.inner (Φ z)
        (mfderiv I J (Φ : M → N) z v) (mfderiv I J (Φ : M → N) z v) ∧
      h.inner (Φ z) (mfderiv I J (Φ : M → N) z v)
        (mfderiv I J (Φ : M → N) z v) ≤ 4 * g.inner z v v)
    (hscalar : ∀ z ∈ riemannianClosedBallOf g p (3 * r / 4),
      metricScalarAt h (Φ z) ≤ ((r/4)⁻¹)^2) :
    ENNReal.ofReal ((κ / 8 ^ Module.finrank ℝ E) * r ^ Module.finrank ℝ E) ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g p r) := by
  let d := Module.finrank ℝ E
  have hpow : 0 < (2:ℝ) ^ d := pow_pos (by norm_num) _
  have hfactor : Real.sqrt ((4:ℝ) ^ d) = 2 ^ d := by
    have heq : (4:ℝ) ^ d = (2 ^ d) ^ 2 := by
      rw [pow_two,← mul_pow]
      norm_num
    rw [heq,Real.sqrt_sq hpow.le]
  have hraw := spatial_noncollapse_lower_from_comparison_chart_cross g h Φ p hr
    hnc hdim hcpt hsource hmetric hscalar
  apply (ENNReal.mul_le_mul_iff_right
    (ne_of_gt (ENNReal.ofReal_pos.mpr hpow)) ENNReal.ofReal_ne_top).mp
  calc
    ENNReal.ofReal ((2:ℝ) ^ d) * ENNReal.ofReal ((κ / 8 ^ d) * r ^ d) =
        ENNReal.ofReal (κ * (r/4) ^ d) := by
      rw [← ENNReal.ofReal_mul hpow.le]
      congr 1
      have heq : (8:ℝ) ^ d = (2:ℝ) ^ d * (4:ℝ) ^ d := by
        rw [← mul_pow]
        norm_num
      rw [heq,div_pow]
      field_simp
    _ ≤ ENNReal.ofReal ((2:ℝ) ^ d) *
        riemannianVolumeMeasure I M g (riemannianBallOf g p r) := by
      simpa only [d,hfactor] using hraw

end RicciFlow.VolumeDichotomy
