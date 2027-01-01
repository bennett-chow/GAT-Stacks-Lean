/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Comparison.SmoothVolumeRatio
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability

/-! A uniform positive smooth volume-ratio floor from actual basepoint
noncollapse at the curvature scale. -/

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

/-- Noncollapse at `δ⁻¹` gives the explicit positive model-ratio floor
`v / modelVolume (-1) n 2` at every smaller radius about a nearby center. -/
theorem smoothVolumeRatio_lower_of_curvature_scale_noncollapse
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {δ v : ℝ} (hδ : 0 < δ)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (p x : M) (hd : riemannianEDistOf g x p ≤ ENNReal.ofReal δ⁻¹)
    (hvol : v * (δ⁻¹) ^ Module.finrank ℝ E ≤
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g p δ⁻¹))
    {r : ℝ} (hr : 0 < r) (hrR : r ≤ 2 * δ⁻¹) :
    v / modelVolume (-1) (Module.finrank ℝ E) 2 ≤
      (smoothVolumeRatio g (-(δ ^ 2)) x r).toReal := by
  have hn : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hR : 0 < δ⁻¹ := inv_pos.mpr hδ
  have h2R : 0 < 2 * δ⁻¹ := by positivity
  have hK : -(δ ^ 2) ≤ 0 := neg_nonpos.mpr (sq_nonneg δ)
  have hRic' : RicciBoundedBelow g
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(δ ^ 2))) := by
    simpa only [Nat.cast_sub hn, Nat.cast_one, mul_neg, neg_mul] using hRic
  have hsub : riemannianBallOf g p δ⁻¹ ⊆ riemannianBallOf g x (2 * δ⁻¹) := by
    intro y hy
    change riemannianEDistOf g x y < ENNReal.ofReal (2 * δ⁻¹)
    have hh := (riemannianEDistOf_triangle g x p y).trans_lt
      (ENNReal.add_lt_add_of_le_of_lt
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hd) hd hy)
    simpa only [← ENNReal.ofReal_add hR.le hR.le, ← two_mul] using hh
  have hvR := hvol.trans (ENNReal.toReal_mono
    (riemannianBall_volume_ne_zero_ne_top g hg x h2R).2 (measure_mono hsub))
  have hmono := (smoothVolumeRatio_comparison g hg hK hRic' x).1 hr h2R hrR
  have hmr : 0 < ENNReal.ofReal (modelVolume (-(δ ^ 2)) (Module.finrank ℝ E) r) :=
    ENNReal.ofReal_pos.mpr (modelVolume_pos hn hr
      ⟨hr.le, fun h => (not_lt_of_ge hK h).elim⟩)
  have hfinite : smoothVolumeRatio g (-(δ ^ 2)) x r ≠ ⊤ :=
    ENNReal.div_ne_top (riemannianBall_volume_ne_zero_ne_top g hg x hr).2 hmr.ne'
  have hmonoReal := ENNReal.toReal_mono hfinite hmono
  have hm : 0 < modelVolume (-1) (Module.finrank ℝ E) 2 :=
    modelVolume_pos hn (by norm_num) ⟨by norm_num, by norm_num⟩
  have hscale : modelVolume (-(δ ^ 2)) (Module.finrank ℝ E) (2 * δ⁻¹) =
      (δ⁻¹) ^ Module.finrank ℝ E * modelVolume (-1) (Module.finrank ℝ E) 2 := by
    simpa only [one_div, inv_inv, one_mul, one_pow, mul_comm] using
      modelVolume_neg_sq_scale 1 δ⁻¹ 2 (Module.finrank ℝ E) zero_le_one hR hn
  have hp : 0 < (δ⁻¹) ^ Module.finrank ℝ E := pow_pos hR _
  have hb : v / modelVolume (-1) (Module.finrank ℝ E) 2 ≤
      (smoothVolumeRatio g (-(δ ^ 2)) x (2 * δ⁻¹)).toReal := by
    rw [smoothVolumeRatio, ENNReal.toReal_div, hscale,
      ENNReal.toReal_ofReal (mul_pos hp hm).le]
    calc
      v / modelVolume (-1) (Module.finrank ℝ E) 2 =
          (v * (δ⁻¹) ^ Module.finrank ℝ E) /
            ((δ⁻¹) ^ Module.finrank ℝ E * modelVolume (-1) (Module.finrank ℝ E) 2) := by
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hvR (mul_pos hp hm).le
  exact hb.trans hmonoReal

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
