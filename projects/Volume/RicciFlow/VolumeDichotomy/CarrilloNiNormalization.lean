/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CarrilloNiAVR
import RicciFlow.VolumeDichotomy.NiScalarLowerBound

/-! Constant metric scaling and normalization adapters for Carrillo--Ni volume decay. -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [ConnectedSpace M] in
/-- The actual ball-volume ratio is unchanged after scaling the metric and radius. -/
theorem ballVolumeRatio_scaleMetric
    (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c) (o : M) (R : ℝ) :
    riemannianVolumeMeasure I M (scaleMetric c hc g)
        (riemannianBallOf (scaleMetric c hc g) o (Real.sqrt c * R)) /
      ENNReal.ofReal ((Real.sqrt c * R) ^ Module.finrank ℝ E) =
    riemannianVolumeMeasure I M g (riemannianBallOf g o R) /
      ENNReal.ofReal (R ^ Module.finrank ℝ E) := by
  rw [riemannianBallOf_scaleMetric, volume_scale_apply, mul_pow,
    ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg c) _),
    ENNReal.ofReal_pow (Real.sqrt_nonneg c)]
  exact ENNReal.mul_div_mul_left _ _
    (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hc)).ne')
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [ConnectedSpace M] in
/-- Zero asymptotic volume ratio for a scaled metric gives the same limit for the original. -/
theorem tendsto_ballVolumeRatio_zero_of_scaleMetric
    (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c) (o : M)
    (h : Tendsto (fun R : ℝ => riemannianVolumeMeasure I M (scaleMetric c hc g)
      (riemannianBallOf (scaleMetric c hc g) o R) /
        ENNReal.ofReal (R ^ Module.finrank ℝ E)) atTop (𝓝 0)) :
    Tendsto (fun R : ℝ => riemannianVolumeMeasure I M g (riemannianBallOf g o R) /
      ENNReal.ofReal (R ^ Module.finrank ℝ E)) atTop (𝓝 0) := by
  have hs := h.comp ((tendsto_const_mul_atTop_of_pos (Real.sqrt_pos.mpr hc)).2
    tendsto_id)
  simpa only [Function.comp_def, ballVolumeRatio_scaleMetric, id_eq] using hs

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] in
/-- A uniform positive scalar lower bound scales back by the metric factor. -/
theorem uniform_scalar_lower_bound_of_scaleMetric
    (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c)
    (h : ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ metricScalarAt (scaleMetric c hc g) x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ metricScalarAt g x := by
  obtain ⟨δ, hδ, hb⟩ := h
  refine ⟨c * δ, mul_pos hc hδ, fun x => ?_⟩
  have hx := mul_le_mul_of_nonneg_left (hb x) hc.le
  rw [metricScalarAt_scaleMetric, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hx
  exact hx

private theorem normalized_notGaussian_of_nonflat
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯} {σ : ℝ}
    (hc : RiemannianMetricComplete g) (hs : gradientRicciSoliton g f σ) (hσ : 0 < σ)
    (C : ℝ) (hflat : ¬ ∀ x, metricRm04At g x = 0) :
    ¬ isGaussianGradientRicciSoliton (E := E) (scaleMetric σ hσ g)
      (f + ContMDiffMap.const (C / σ)) 1 := by
  intro hGaussian
  have hGaussian' : isGaussianGradientRicciSoliton (E := E) (scaleMetric σ hσ g) f 1 :=
    (isGaussianGradientRicciSoliton_add_const (I := I) (g := scaleMetric σ hσ g)
      (f := f) (σ := 1) (C / σ)).mp hGaussian
  exact hflat ((gradientRicciSoliton_isGaussian_iff_metricRm04At_eq_zero hc hs hσ).1
    ((isGaussianGradientRicciSoliton_scaleMetric (I := I) hσ).mp hGaussian'))

omit [ConnectedSpace M] in
/-- Reduction of the published arbitrary-normalization statement to normalized shrinkers. -/
theorem carrilloNiShrinkerZeroAVRStatement_of_normalized
    (hN : ∀ (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯),
      normalizedGradientRicciSoliton g f →
      (∀ x, ∀ v : TangentSpace I x, 0 ≤ ricciTensor g x v v) →
      (¬ isGaussianGradientRicciSoliton (E := E) g f 1) →
      ∀ o : M, Tendsto (fun R : ℝ => riemannianVolumeMeasure I M g
        (riemannianBallOf g o R) / ENNReal.ofReal (R ^ Module.finrank ℝ E))
          atTop (𝓝 0))
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (σ : ℝ) :
    CarrilloNiShrinkerZeroAVRStatement g f σ := by
  intro hconn hc hs hσ hRic hflat o
  let := hconn
  obtain ⟨C, hn⟩ := gradientRicciSoliton_exists_normalized hc hs hσ
  apply tendsto_ballVolumeRatio_zero_of_scaleMetric g σ hσ o
  apply hN _ _ hn
  · intro x v
    rw [ricciTensor_scaleMetric]
    exact hRic x v
  · exact normalized_notGaussian_of_nonflat hc hs hσ C hflat

/-- Ni's uniform positive scalar lower bound at every positive soliton normalization. -/
theorem gradientRicciSoliton_scalar_uniform_pos_of_ricci_nonneg
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯} {σ : ℝ}
    (hc : RiemannianMetricComplete g) (hs : gradientRicciSoliton g f σ) (hσ : 0 < σ)
    (hRic : ∀ x, ∀ v : TangentSpace I x, 0 ≤ ricciTensor g x v v)
    (hnot : ¬ isGaussianGradientRicciSoliton (E := E) g f σ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ metricScalarAt g x := by
  obtain ⟨C, hn⟩ := gradientRicciSoliton_exists_normalized hc hs hσ
  apply uniform_scalar_lower_bound_of_scaleMetric g σ hσ
  apply normalizedGradientRicciSoliton_scalar_uniform_pos_of_ricci_nonneg hn
  · intro x v
    rw [ricciTensor_scaleMetric]
    exact hRic x v
  · apply normalized_notGaussian_of_nonflat hc hs hσ C
    intro hflat
    exact hnot ((gradientRicciSoliton_isGaussian_iff_metricRm04At_eq_zero hc hs hσ).2 hflat)

end RicciFlow.VolumeDichotomy
