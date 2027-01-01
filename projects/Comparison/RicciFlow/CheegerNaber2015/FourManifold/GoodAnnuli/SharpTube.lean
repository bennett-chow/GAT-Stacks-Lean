/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.GoodAnnuli.Uniform
import RicciFlow.CheegerNaber2015.FourManifold.GoodAnnuli.WindowCount
import RicciFlow.CheegerNaber2015.FourManifold.GoodAnnuli.BudgetTube
import RicciFlow.CheegerNaber2015.Stratification.VolumeEnergy

/-! The sharp four-dimensional harmonic-radius estimate in (1.15). -/
noncomputable section
open Manifold Filter Set Metric MeasureTheory
open scoped ContDiff Manifold Topology ENNReal NNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Curvature Tensor0SBundle Integral.Measure HarmonicRadius VolumeScales
local notation "E" => EuclideanSpace ℝ (Fin 4)

/-- The sharp tube-volume exponent holds for the uniformly elliptic harmonic radius.
Noncollapse and the tensor Ricci bound are measured on the original manifold. -/
theorem exists_sharp_ellipticHarmonicRadius_tube_constant {v : ℝ} (hv : 0 < v) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (_hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      v ≤ (riemannianVolumeMeasure (𝓡 4) M g).real (riemannianBallOf g p 1) →
      ∀ r : ℝ, 0 < r → r ≤ 1 → riemannianVolumeMeasure (𝓡 4) M g (riemannianTube g r
        (riemannianBallOf g p 1 ∩ {x | ellipticHarmonicRadius g (1/2) 2 x ≤ ENNReal.ofReal r})) ≤
          ENNReal.ofReal C * ENNReal.ofReal (r^4) := by
  obtain ⟨L, η, t, c, hL, hη, ht, hc, H⟩ := exists_ellipticHarmonicRadius_bound_on_pinched_annuli hv
  obtain ⟨j, hjt, hjL⟩ := exists_dyadic_window_start hL ht
  obtain ⟨m, hm⟩ := exists_volume_window_length (γ := (1/2 : ℝ≥0)) (by norm_num) hL
  have hm' : dyadicRadius m * L ≤ L⁻¹ := by simpa [dyadicRadius] using hm
  let V := Real.log (modelVolume (-1) 4 2 / v)
  let N := j + ⌊(m : ℝ)*V/η⌋₊
  let K : ℕ := (annularNetCount (min (c/8) (1/4)))^(N+1)
  let C := (K : ℝ) * euclideanUnitBallVolume 4 * Real.exp 6 * 16
  have hC : 0 ≤ C := by dsimp only [C]; positivity [euclideanUnitBallVolume_pos 4]
  refine ⟨C+1, by linarith, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvol r hr hr₁
  let P x := logVolumeRatio g 1 x
  let Bad (x : M) := {i : ℕ | i < j ∨ η ≤ P x (L * dyadicRadius i) - P x (dyadicRadius i / L)}
  have hl := ricciBoundedBelow_of_metricRicci_norm_le g 3 hRic
  have hl' : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-1)) := by
    simpa using hl
  have hbudget (x : M) (hx : x ∈ riemannianBallOf g p 1) : (Bad x).encard ≤ N := by
    apply encard_wide_dyadic_windows (P x) (logVolumeRatio_monotoneOn g hg zero_le_one hl' x)
      (fun s hs => logVolumeRatio_nonneg g hg zero_le_one hl' x hs) hL hη _ j m hjL hm'
    simpa [V] using logVolumeRatio_le_log_model_div_noncollapse g hg zero_le_one hv hl' p hvol hx
      zero_lt_one (by norm_num : (1 : ℝ) ≤ 2)
  have hAnn (x : M) (hx : x ∈ riemannianBallOf g p 1) (i : ℕ) (hi : i ∉ Bad x)
      (y : M) (_ : y ∈ riemannianBallOf g p 1)
      (hy : dyadicRadius i / 2 ≤ (riemannianEDistOf g x y).toReal)
      (hy' : (riemannianEDistOf g x y).toReal < 2 * dyadicRadius i) :
      ENNReal.ofReal (c * dyadicRadius i) ≤ ellipticHarmonicRadius g (1/2) 2 y := by
    have him : j ≤ i := le_of_not_gt fun h => hi (Or.inl h)
    have hpin : P x (L*dyadicRadius i) - P x (dyadicRadius i/L) ≤ η :=
      (lt_of_not_ge fun h => hi (Or.inr h)).le
    rw [riemannianEDistOf_comm] at hy hy'
    exact H M g hg hRic p hvol x hx _ (dyadicRadius_pos i)
      ((dyadicRadius_antitone him).trans hjt) hpin y hy hy'.le
  have h := sharp_tube_le_of_annular_budget g hg (by simp) hl p hc
    (ellipticHarmonicRadius g (1/2) 2) Bad N hbudget hAnn hr hr₁
  apply h.trans
  rw [← ENNReal.ofReal_mul (show 0 ≤ C+1 by linarith)]
  apply ENNReal.ofReal_le_ofReal
  have he : ((annularNetCount (min (c / 8) (1 / 4)) : ℝ) ^ (N + 1)) = (K : ℝ) := by
    dsimp only [K]; push_cast; rfl
  rw [he]
  exact mul_le_mul_of_nonneg_right (by change C ≤ C+1; linarith) (by positivity)

/-- Formula (1.15) for the harmonic radius of Definition 2.9, with one constant
for every complete original four-manifold satisfying the stated Ricci and volume bounds. -/
theorem exists_sharp_harmonicRadius_tube_constant {v : ℝ} (hv : 0 < v) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (_hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      v ≤ (riemannianVolumeMeasure (𝓡 4) M g).real (riemannianBallOf g p 1) →
      ∀ r : ℝ, 0 < r → r ≤ 1 → riemannianVolumeMeasure (𝓡 4) M g (riemannianTube g r
        (riemannianBallOf g p 1 ∩ {x | harmonicRadius g x ≤ ENNReal.ofReal r})) ≤
          ENNReal.ofReal C * ENNReal.ofReal (r^4) := by
  obtain ⟨C, hC, H⟩ := exists_sharp_ellipticHarmonicRadius_tube_constant hv
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvol r hr hr₁
  refine (measure_mono ?_).trans (H M g hg p hRic hvol r hr hr₁)
  rintro y ⟨x, ⟨hx, hxr⟩, hy⟩
  exact ⟨x, ⟨hx, (ellipticHarmonicRadius_le g (1/2) 2 x).trans hxr⟩, hy⟩

end DifferentialGeometry.FourManifold
