/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.FixedWindow.OriginalProfile
import RicciFlow.CheegerNaber2015.FourManifold.GoodScales.Scaling

/-! Every fixed interior radial interval inherits the vanishing logarithmic volume drop. -/
noncomputable section
open Set Metric Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open Integral.Measure Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian
local notation "V" => EuclideanSpace ℝ (Fin 4)
variable (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace V (M i)]
  [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, ConnectedSpace (M i)] [∀ i, T2Space (TangentBundle (𝓡 4) (M i))]
  (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
  (p : ∀ i, M i)
private local instance (i : ℕ) : MeasurableSpace (M i) := borel (M i)
private local instance (i : ℕ) : BorelSpace (M i) := ⟨rfl⟩

include hg
private local instance : NeZero (Module.finrank ℝ V) := ⟨by simp⟩

/-- Propagation from the printed pair of endpoints to *any* two positive radii at
most four, including pairs wholly below the input interval. -/
theorem tendsto_logVolumeRatio_sub_of_fixed_window {δ : ℕ → ℝ} (hδ : ∀ i, 0 ≤ δ i)
    (hδ₀ : Tendsto δ atTop (𝓝 0)) (hRic : ∀ i, RicciBoundedBelow (g i) (-3 * δ i))
    (hpin : Tendsto (fun i => logVolumeRatio (g i) (δ i) (p i) 4 -
      logVolumeRatio (g i) (δ i) (p i) (1 / 4)) atTop (𝓝 0))
    {a b : ℝ} (ha : 0 < a) (ha' : a ≤ 4) (hb : 0 < b) (hb' : b ≤ 4) :
    Tendsto (fun i => logVolumeRatio (g i) (δ i) (p i) b -
      logVolumeRatio (g i) (δ i) (p i) a) atTop (𝓝 0) := by
  let B := fun i s => (riemannianVolumeMeasure (𝓡 4) (M i) (g i)).real
    (riemannianBallOf (g i) (p i) s)
  let q (i : ℕ) := Real.sqrt (δ i)
  have hq i : 0 ≤ q i := Real.sqrt_nonneg _
  have hq₀ : Tendsto q atTop (𝓝 0) := by simpa [q] using hδ₀.sqrt
  let U i := hyperbolicRadialVolume (q i) 3
  have hU i r (hr : 0 < r) : 0 < U i r := hyperbolicRadialVolume_pos (hq i) hr
  have hB i r (hr : 0 < r) : 0 < B i r := riemannianBall_volume_real_pos (g i) (hg i) _ hr
  let w := 4 * euclideanUnitBallVolume 4
  have hw : 0 < w := by dsimp [w]; positivity [euclideanUnitBallVolume_pos 4]
  have hA (i : ℕ) (r : ℝ) : modelVolume (-(δ i)) 4 r = w*U i r := by
    rw [← Real.sq_sqrt (hδ i),modelVolume_neg_sq _ 4 r (Real.sqrt_nonneg _)]
    norm_num [w,U,q]
  have H₁ := tendsto_ball_volume_ratio_of_fixed_window M g hg p hδ hδ₀ hRic hpin ha ha' hb hb'
  have H₂ := tendsto_hyperbolicRadialVolume_ratio_zero 3 ha hb.le q (.of_forall hq) hq₀
  have hl := (H₂.div H₁ (pow_pos (div_pos hb ha) 4).ne').log (by positivity)
  rw [show (3+1:ℕ) = 4 by decide,div_self (pow_pos (div_pos hb ha) 4).ne',Real.log_one] at hl
  apply hl.congr fun i => ?_
  change Real.log ((U i b/U i a)/(B i b/B i a)) =
    -Real.log (B i b/modelVolume (-(δ i)) (Module.finrank ℝ V) b) -
    -Real.log (B i a/modelVolume (-(δ i)) (Module.finrank ℝ V) a)
  rw [finrank_euclideanSpace_fin,hA,hA]
  simp (disch := positivity [hU i _ ha,hU i _ hb,hB i _ ha,hB i _ hb]) only
    [Real.log_div,Real.log_mul]
  ring

end DifferentialGeometry.FourManifold
