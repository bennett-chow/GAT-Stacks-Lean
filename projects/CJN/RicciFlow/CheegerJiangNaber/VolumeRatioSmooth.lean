/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.VolumeRatio
import RicciFlow.Geometry.Measure.CanonicalHausdorffVolume
import RicciFlow.Geometry.Comparison.SmoothVolumeRatio
import RicciFlow.Geometry.Comparison.MovingBallAverages

/-! Exact agreement of the neck volume ratio and actual smooth Riemannian
volume ratio, including the density extension at radius zero. -/

noncomputable section
open Filter Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Manifold Topology
namespace CheegerJiangNaber
open DifferentialGeometry Integral.Measure Geometry.Riemannian BonnetMyers
open DifferentialGeometry.Geometry.Metric VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

omit [I.Boundaryless] in
/-- The two positive-scale ratios are equal for the same model curvature. -/
theorem positiveScaleVolumeRatio_eq_smoothVolumeRatio
    (g : SmoothRiemannianMetric I M)
    (K : ℝ) (x : M) {r : ℝ} (hr : 0 < r) :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    positiveScaleVolumeRatio (Module.finrank ℝ E) K x r = smoothVolumeRatio g K x r := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have he (y z : M) : edist y z = riemannianEDistOf g y z := rfl
  have hball : ball x r = riemannianBallOf g x r := by
    ext y
    change dist y x < r ↔ riemannianEDistOf g x y < ENNReal.ofReal r
    rw [← he, edist_comm, edist_dist, ENNReal.ofReal_lt_ofReal_iff hr]
  rw [positiveScaleVolumeRatio,
    canonical_normalizedHausdorffMeasure_eq_riemannianVolumeMeasure g, hball]
  rfl

omit [ConnectedSpace M] in
/-- Positive-scale smooth ratios are strictly positive and finite. The logarithm
of their real value therefore uses neither a zero denominator nor infinity. -/
theorem smoothVolumeRatio_pos_ne_top [NeZero (Module.finrank ℝ E)]
    [T2Space (TangentBundle I M)] (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) {K : ℝ} (hK : K ≤ 0)
    (x : M) {r : ℝ} (hr : 0 < r) :
    0 < smoothVolumeRatio g K x r ∧ smoothVolumeRatio g K x r ≠ ⊤ := by
  have hv := riemannianBall_volume_ne_zero_ne_top g hg x hr
  have hm : 0 < ENNReal.ofReal (modelVolume K (Module.finrank ℝ E) r) :=
    ENNReal.ofReal_pos.mpr (modelVolume_pos
      (Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)) hr ⟨hr.le, fun h => (not_lt_of_ge hK h).elim⟩)
  exact ⟨ENNReal.div_pos hv.1 ENNReal.ofReal_ne_top,
    ne_top_of_lt (ENNReal.div_lt_top hv.2 hm.ne')⟩

/-- Bishop--Gromov identifies the supremum-based density with the smooth density
one, and proves monotonicity on the full nonnegative radius domain. -/
theorem volumeRatio_smooth_comparison [NeZero (Module.finrank ℝ E)]
    [T2Space (TangentBundle I M)] (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) {K : ℝ} (hK : K ≤ 0)
    (hRic : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * K)) (x : M) :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    volumeRatio (Module.finrank ℝ E) K x 0 = 1 ∧
      Antitone (volumeRatio (Module.finrank ℝ E) K x) ∧
      ∀ r : ℝ≥0, 0 < volumeRatio (Module.finrank ℝ E) K x r ∧
        volumeRatio (Module.finrank ℝ E) K x r ≤ 1 := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  obtain ⟨hmono, hlim, hupper⟩ := smoothVolumeRatio_comparison g hg hK hRic x
  have he (r : ℝ) (hr : 0 < r) := positiveScaleVolumeRatio_eq_smoothVolumeRatio g K x hr
  have hzero : volumeRatio (Module.finrank ℝ E) K x 0 = 1 := by
    apply le_antisymm
    · simp only [volumeRatio, ↓reduceIte]
      exact iSup_le fun r => iSup_le fun hr => (he r hr).trans_le (hupper r hr)
    · apply le_of_tendsto hlim
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [← he r hr]
      exact positiveScaleVolumeRatio_le_density (Module.finrank ℝ E) K x hr
  have hpos (r : ℝ≥0) (hr : 0 < r) :
      volumeRatio (Module.finrank ℝ E) K x r = smoothVolumeRatio g K x r := by
    rw [volumeRatio_of_pos _ _ _ hr, he r (by exact_mod_cast hr)]
  refine ⟨hzero, ?_, ?_⟩
  · intro r R hrR
    by_cases hr : r = 0
    · subst r
      by_cases hR : R = 0
      · subst R; exact le_rfl
      · rw [hzero, hpos R (pos_iff_ne_zero.mpr hR)]
        exact hupper R (by exact_mod_cast (pos_iff_ne_zero.mpr hR))
    · have hr' := pos_iff_ne_zero.mpr hr
      have hR := hr'.trans_le hrR
      rw [hpos r hr', hpos R hR]
      exact hmono (by exact_mod_cast hr') (by exact_mod_cast hR) (by exact_mod_cast hrR)
  · intro r
    by_cases hr : r = 0
    · subst r; rw [hzero]; exact ⟨zero_lt_one, le_rfl⟩
    · have hr' : 0 < (r : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hr)
      rw [hpos r (pos_iff_ne_zero.mpr hr)]
      exact ⟨(smoothVolumeRatio_pos_ne_top g hg hK x hr').1, hupper r hr'⟩

end CheegerJiangNaber
