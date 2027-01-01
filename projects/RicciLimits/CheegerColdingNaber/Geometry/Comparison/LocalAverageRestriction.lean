/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.LocalVolumeRatio
import CheegerColdingNaber.Geometry.Measure.BallProbability

/-! Vanishing normalized nonnegative errors restrict under local Ricci control. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- A normalized nonnegative error tending to zero on a larger controlled
ball also tends to zero on every fixed smaller concentric positive-radius ball.
Only a local eventual Ricci bound is needed; there is no absolute noncollapse input. -/
theorem tendsto_normalized_ball_integral_zero_of_larger_ball
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {q r R : ℝ} (hq : 0 ≤ q) (hr : 0 < r) (hrR : r ≤ R)
    (hRic : ∀ᶠ i in atTop, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) R)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (f : ∀ i, M i → ℝ) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ i, IntegrableOn (f i) (riemannianBallOf (g i) (o i) R)
      (riemannianVolumeMeasure I (M i) (g i))) →
    (∀ i x, 0 ≤ f i x) →
    Tendsto (fun i => (∫ x in riemannianBallOf (g i) (o i) R, f i x
      ∂riemannianVolumeMeasure I (M i) (g i)) /
      (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) R))
      atTop (𝓝 0) →
    Tendsto (fun i => (∫ x in riemannianBallOf (g i) (o i) r, f i x
      ∂riemannianVolumeMeasure I (M i) (g i)) /
      (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) r))
      atTop (𝓝 0) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hfi hf0 hlim
  let μ (i : ℕ) := riemannianVolumeMeasure I (M i) (g i)
  let A (i : ℕ) := riemannianBallOf (g i) (o i) r
  let B (i : ℕ) := riemannianBallOf (g i) (o i) R
  let V := hyperbolicRadialVolume q (Module.finrank ℝ E - 1) R /
    hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r
  have hV : 0 ≤ V := (div_pos (hyperbolicRadialVolume_pos hq (hr.trans_le hrR))
    (hyperbolicRadialVolume_pos hq hr)).le
  have hsub (i : ℕ) : A i ⊆ B i := by
    intro x hx
    exact (show riemannianEDistOf (g i) (o i) x < ENNReal.ofReal r from hx).trans_le
      (ENNReal.ofReal_le_ofReal hrR)
  have hA (i : ℕ) : μ i (A i) ≠ 0 ∧ μ i (A i) ≠ ⊤ :=
    riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i) hr
  have hB (i : ℕ) : μ i (B i) ≠ 0 ∧ μ i (B i) ≠ ⊤ :=
    riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i) (hr.trans_le hrR)
  have hAp (i : ℕ) : 0 < (μ i).real (A i) := ENNReal.toReal_pos (hA i).1 (hA i).2
  have hBp (i : ℕ) : 0 < (μ i).real (B i) := ENNReal.toReal_pos (hB i).1 (hB i).2
  apply squeeze_zero' (Eventually.of_forall fun i =>
    div_nonneg (integral_nonneg (hf0 i)) (hAp i).le) ?_
    (by simpa only [mul_zero] using hlim.const_mul V)
  filter_upwards [hRic] with i hi
  have hmass : μ i (B i) ≤ ENNReal.ofReal V * μ i (A i) :=
    riemannianBallOf_volume_le_hyperbolic_ratio (g i) (hg i) (o i) hq hr hrR hi
  have hratio : (μ i).real (B i) / (μ i).real (A i) ≤ V := by
    apply (div_le_iff₀ (hAp i)).mpr
    have hh := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hA i).2) hmass
    simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hV] using hh
  have hint : (∫ x in A i, f i x ∂μ i) ≤ ∫ x in B i, f i x ∂μ i :=
    setIntegral_mono_set (hfi i) (Eventually.of_forall (hf0 i)) (Eventually.of_forall (hsub i))
  calc
    (∫ x in A i, f i x ∂μ i) / (μ i).real (A i) ≤
        (∫ x in B i, f i x ∂μ i) / (μ i).real (A i) :=
      div_le_div_of_nonneg_right hint (hAp i).le
    _ = ((μ i).real (B i) / (μ i).real (A i)) *
        ((∫ x in B i, f i x ∂μ i) / (μ i).real (B i)) := by
      field_simp [(hAp i).ne', (hBp i).ne']
    _ ≤ V * ((∫ x in B i, f i x ∂μ i) / (μ i).real (B i)) :=
      mul_le_mul_of_nonneg_right hratio (div_nonneg (integral_nonneg (hf0 i)) (hBp i).le)
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
