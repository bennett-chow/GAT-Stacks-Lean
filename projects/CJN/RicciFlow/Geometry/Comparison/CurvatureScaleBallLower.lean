/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Comparison.VolumeRatioLowerBound
import RicciFlow.Geometry.Comparison.ModelVolumeComparison

/-! Actual Euclidean-power ball-volume lower bounds from noncollapse at the
curvature scale and the canonical smooth Bishop--Gromov comparison. -/

noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Integral.Measure BonnetMyers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Noncollapse at the basepoint curvature scale yields an explicit positive
Euclidean-volume coefficient at every nearby center and smaller radius. -/
theorem ball_volume_lower_of_curvature_scale_noncollapse
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {δ v : ℝ} (hδ : 0 < δ) (hv : 0 ≤ v)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (p x : M) (hd : riemannianEDistOf g x p ≤ ENNReal.ofReal δ⁻¹)
    (hvol : v * (δ⁻¹) ^ Module.finrank ℝ E ≤
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g p δ⁻¹))
    {r : ℝ} (hr : 0 < r) (hrR : r ≤ 2 * δ⁻¹) :
    (v * euclideanUnitBallVolume (Module.finrank ℝ E) /
      modelVolume (-1) (Module.finrank ℝ E) 2) * r ^ Module.finrank ℝ E ≤
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g x r) := by
  let n := Module.finrank ℝ E
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hK : -(δ ^ 2) ≤ 0 := neg_nonpos.mpr (sq_nonneg δ)
  have hm : 0 < modelVolume (-(δ ^ 2)) n r :=
    modelVolume_pos hn hr ⟨hr.le, fun h => (not_lt_of_ge hK h).elim⟩
  have hM : 0 < modelVolume (-1) n 2 :=
    modelVolume_pos hn (by norm_num) ⟨by norm_num, by norm_num⟩
  have hratio := smoothVolumeRatio_lower_of_curvature_scale_noncollapse
    g hg hδ hRic p x hd hvol hr hrR
  rw [smoothVolumeRatio, ENNReal.toReal_div, ENNReal.toReal_ofReal hm.le] at hratio
  have hbound := (le_div_iff₀ hm).mp hratio
  have hmodel : euclideanUnitBallVolume n * r ^ n ≤ modelVolume (-(δ ^ 2)) n r := by
    simpa only [modelVolume_zero n r hn] using (modelVolume_euclidean_bounds n hK hr.le).1
  calc
    _ = (v / modelVolume (-1) n 2) * (euclideanUnitBallVolume n * r ^ n) := by ring
    _ ≤ (v / modelVolume (-1) n 2) * modelVolume (-(δ ^ 2)) n r :=
      mul_le_mul_of_nonneg_left hmodel (div_nonneg hv hM.le)
    _ ≤ _ := hbound

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
