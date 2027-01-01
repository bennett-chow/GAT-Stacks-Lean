/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.SmoothVolumePinching
import RicciFlow.Geometry.Comparison.VolumeRatioUnitLower

/-! Neck pinching promotes unit-ball noncollapse to the curvature scale with
an explicit dimension-dependent loss. -/

noncomputable section
open Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold ENNReal NNReal
namespace CheegerJiangNaber
open DifferentialGeometry Integral.Measure Geometry.Riemannian.VolumeComparison
  Geometry.Riemannian.BonnetMyers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- The unit-ball volume bound and actual base-center pinching imply the
all-scale noncollapse needed by the entropy theorem. The numerical volume
constant becomes `v/(2 exp(n-1))`; it is not silently renamed to `v`. -/
theorem smooth_neck_noncollapse_to_curvature_scale
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {k : ℕ} {δ : ℝ≥0} (hδ : δ ≤ 1) {η : ℝ} {p : M} {v : ℝ} (hv : 0 ≤ v)
    (hsmall : (δ : ℝ) ^ 2 ≤ v / (2 * unitModelVolumeUpper (Module.finrank ℝ E))) :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    ∀ N : NeckGeometry (Module.finrank ℝ E) k δ η p,
      RicciBoundedBelow g (((Module.finrank ℝ E : ℝ) - 1) * N.comparisonCurvature) →
      (N.radius ⟨p, N.base_mem⟩ : ℝ) ≤ 1 →
      v ≤ (riemannianVolumeMeasure I M g).real (riemannianBallOf g p 1) →
      ∀ r : ℝ, 0 < r → r ≤ (δ : ℝ)⁻¹ →
        (v / (2 * Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ))) *
          r ^ Module.finrank ℝ E ≤
            (riemannianVolumeMeasure I M g).real (riemannianBallOf g p r) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro N hRic hbase hvol r hr hrR
  let n := Module.finrank ℝ E
  let C := unitModelVolumeUpper n
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hC : 0 < C := unitModelVolumeUpper_pos n
  have hδR : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ
  have hKlo : -1 ≤ N.comparisonCurvature := by
    have hh := N.comparison_lower
    have hz := δ.coe_nonneg
    nlinarith
  have hRic' : RicciBoundedBelow g (((n - 1 : ℕ) : ℝ) * N.comparisonCurvature) := by
    simpa only [Nat.cast_sub hn, Nat.cast_one] using hRic
  obtain ⟨_, hmono, hbound⟩ := volumeRatio_smooth_comparison g hg N.comparison_nonpos hRic' p
  let V := volumeRatio n N.comparisonCurvature p
  have hfinite (s : ℝ≥0) : V s ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hbound s).2
  have he (s : ℝ≥0) (hs : 0 < s) : V s = smoothVolumeRatio g N.comparisonCurvature p s := by
    dsimp only [V, n]
    rw [volumeRatio_of_pos _ _ _ hs,
      positiveScaleVolumeRatio_eq_smoothVolumeRatio g _ _ (by exact_mod_cast hs)]
  let x : N.centers := ⟨p, N.base_mem⟩
  have hinner : δ * N.radius x ≤ 1 := by
    have hh := mul_le_mul hδR hbase (N.radius x).coe_nonneg zero_le_one
    exact_mod_cast (show (δ : ℝ) * N.radius x ≤ 1 by simpa using hh)
  have hunit : v / C ≤ (V 1).toReal := by
    rw [he 1 zero_lt_one]
    exact smoothVolumeRatio_one_lower_of_volume g p hv hKlo N.comparison_nonpos hvol
  have hunitInner := ENNReal.toReal_mono (hfinite (δ * N.radius x)) (hmono hinner)
  have hp := (volumeRatioPinched_iff_abs_toReal (hfinite δ⁻¹)
    (hfinite (δ * N.radius x))).mp (N.pinched x)
  have hspan := (abs_lt.mp hp).1
  have hsplit : v / C = 2 * (v / (2 * C)) := by ring
  have houter : v / (2 * C) ≤ (V δ⁻¹).toReal := by
    change (δ : ℝ) ^ 2 ≤ v / (2 * C) at hsmall
    change -(↑(δ ^ 2) : ℝ) < (V δ⁻¹).toReal - (V (δ * N.radius x)).toReal at hspan
    rw [NNReal.coe_pow] at hspan
    linarith
  let rN : ℝ≥0 := ⟨r, hr.le⟩
  have hratio := houter.trans (ENNReal.toReal_mono (hfinite rN)
    (hmono (show rN ≤ δ⁻¹ by exact_mod_cast hrR)))
  rw [he rN (show 0 < rN from hr)] at hratio
  change v / (2 * C) ≤ (smoothVolumeRatio g N.comparisonCurvature p r).toReal at hratio
  have hm : 0 < modelVolume N.comparisonCurvature n r :=
    modelVolume_pos hn hr ⟨hr.le, fun h => (not_lt_of_ge N.comparison_nonpos h).elim⟩
  rw [smoothVolumeRatio, ENNReal.toReal_div, ENNReal.toReal_ofReal hm.le] at hratio
  have hmass := (le_div_iff₀ hm).mp hratio
  have hmodel := (modelVolume_euclidean_bounds n N.comparison_nonpos hr.le).1
  rw [modelVolume_zero n r hn] at hmodel
  calc
    _ = (v / (2 * C)) * (euclideanUnitBallVolume n * r ^ n) := by
      dsimp only [C, unitModelVolumeUpper]
      field_simp [(euclideanUnitBallVolume_pos n).ne']
      dsimp only [n]
      ring
    _ ≤ (v / (2 * C)) * modelVolume N.comparisonCurvature n r :=
      mul_le_mul_of_nonneg_left hmodel (div_nonneg hv (by positivity))
    _ ≤ _ := hmass

end CheegerJiangNaber
