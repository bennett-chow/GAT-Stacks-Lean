/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.Basic
import RicciFlow.CheegerJiangNaber.VolumeRatioSmooth
import RicciFlow.CheegerJiangNaber.VolumePinchingInterval
import RicciFlow.CheegerJiangNaber.Entropy.BufferedPinchingScales

/-! Actual neck pinching supplies the buffered smooth-ratio tests. -/

noncomputable section
open Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold ENNReal NNReal
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- The actual neck condition controls any pair of positive intermediate smooth
radii. A zero inner neck radius uses the proved density extension, not 0/0. -/
theorem smooth_neck_volume_pinching_between
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : M} :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    ∀ N : NeckGeometry (Module.finrank ℝ E) k δ η p,
      RicciBoundedBelow g (((Module.finrank ℝ E : ℝ) - 1) * N.comparisonCurvature) →
      ∀ x : N.centers, ∀ a b : ℝ, 0 < a → 0 < b →
        (δ : ℝ) * N.radius x ≤ a → a ≤ (δ : ℝ)⁻¹ →
        (δ : ℝ) * N.radius x ≤ b → b ≤ (δ : ℝ)⁻¹ →
        |(smoothVolumeRatio g N.comparisonCurvature (x : M) a).toReal -
          (smoothVolumeRatio g N.comparisonCurvature (x : M) b).toReal| < (δ : ℝ) ^ 2 := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro N hRic x a b ha hb hla hau hlb hbu
  have hn : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hRic' : RicciBoundedBelow g
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * N.comparisonCurvature) := by
    simpa only [Nat.cast_sub hn, Nat.cast_one] using hRic
  obtain ⟨_, hmono, hbound⟩ := volumeRatio_smooth_comparison g hg N.comparison_nonpos hRic' (x : M)
  let aN : ℝ≥0 := ⟨a, ha.le⟩
  let bN : ℝ≥0 := ⟨b, hb.le⟩
  have hp := (N.pinched x).abs_sub_toReal_lt_of_between hmono
    (fun r => ne_top_of_le_ne_top ENNReal.one_ne_top (hbound r).2)
    (a := aN) (b := bN) (by exact_mod_cast hla) (by exact_mod_cast hau)
    (by exact_mod_cast hlb) (by exact_mod_cast hbu)
  have he (r : ℝ≥0) (hr : 0 < r) :
      volumeRatio (Module.finrank ℝ E) N.comparisonCurvature (x : M) r =
        smoothVolumeRatio g N.comparisonCurvature (x : M) r := by
    rw [volumeRatio_of_pos _ _ _ hr,
      positiveScaleVolumeRatio_eq_smoothVolumeRatio g _ _ (by exact_mod_cast hr)]
  rw [he aN (show 0 < aN from ha), he bN (show 0 < bN from hb)] at hp
  change |(smoothVolumeRatio g N.comparisonCurvature (x : M) a).toReal -
    (smoothVolumeRatio g N.comparisonCurvature (x : M) b).toReal| < (δ : ℝ) ^ 2 at hp
  exact hp

/-- The comparison tolerance `4δ` places both pinching radii inside the neck's
actual interval at every positive time from the center cutoff through two. -/
theorem smooth_neck_buffered_volume_pinching
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {k : ℕ} {δ : ℝ≥0} (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 4) {η : ℝ} {p : M} :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    ∀ N : NeckGeometry (Module.finrank ℝ E) k δ η p,
      RicciBoundedBelow g (((Module.finrank ℝ E : ℝ) - 1) * N.comparisonCurvature) →
      ∀ x : N.centers, ∀ t : ℝ, 0 < t → (N.radius x : ℝ) ^ 2 / 4 ≤ t → t ≤ 2 →
        |(smoothVolumeRatio g N.comparisonCurvature (x : M)
            (Real.sqrt t * (4 * (δ : ℝ))⁻¹)).toReal -
          (smoothVolumeRatio g N.comparisonCurvature (x : M)
            (Real.sqrt t * (4 * (δ : ℝ)))).toReal| ≤ 4 * (δ : ℝ) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro N hRic x t ht hfloor ht2
  have hδR : 0 < (δ : ℝ) := by exact_mod_cast hδ
  have hδsmallR : (δ : ℝ) ≤ 1 / 4 := by exact_mod_cast hδsmall
  obtain ⟨hl, hab, hu, _, _⟩ := buffered_neck_pinching_scales hδR hδsmallR
    (N.radius x).coe_nonneg ht hfloor ht2
  have hh := smooth_neck_volume_pinching_between g hg N hRic x
    (Real.sqrt t * (4 * (δ : ℝ))⁻¹) (Real.sqrt t * (4 * (δ : ℝ)))
    (by positivity) (by positivity) (hl.trans hab) hu hl (hab.trans hu)
  exact hh.le.trans (by nlinarith)

end CheegerJiangNaber
