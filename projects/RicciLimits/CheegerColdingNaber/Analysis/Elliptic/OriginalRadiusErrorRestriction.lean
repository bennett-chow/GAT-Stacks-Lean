/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.LocalVolumeRatio
import CheegerColdingNaber.Geometry.Measure.BallProbability

/-! Localizing original squared errors using actual ball volumes. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Original nonnegative errors on a fixed larger ball yield a vanishing
all-index error parameter on the radius-two ball. The actual volume ratio is
controlled by local Ricci comparison; no lower volume bound is assumed. -/
theorem exists_original_radius_error_restriction
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {R : ℝ} (hR : 2 ≤ R)
    (κ : ℕ → ℝ) (hκ : ∀ i, 0 ≤ κ i) (hκzero : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) R)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ i)))
    (f : ∀ i, M i → ℝ) (hf : ∀ i x, 0 ≤ f i x) :
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    (∀ i, IntegrableOn (f i) (riemannianBallOf (g i) (o i) R)
      (riemannianVolumeMeasure I (M i) (g i))) →
    (∀ i, (∫ x in riemannianBallOf (g i) (o i) R, f i x
      ∂riemannianVolumeMeasure I (M i) (g i)) ≤
      (κ i) ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
        (riemannianBallOf (g i) (o i) R)) →
    ∃ δ : ℕ → ℝ, (∀ i, κ i ≤ δ i) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 2)
          (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ i)) ∧
        IntegrableOn (f i) (riemannianBallOf (g i) (o i) 2)
          (riemannianVolumeMeasure I (M i) (g i)) ∧
        (∫ x in riemannianBallOf (g i) (o i) 2, f i x
          ∂riemannianVolumeMeasure I (M i) (g i)) ≤
          (δ i) ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
            (riemannianBallOf (g i) (o i) 2) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hfi hbound
  let μ (i : ℕ) := riemannianVolumeMeasure I (M i) (g i)
  let A (i : ℕ) := riemannianBallOf (g i) (o i) 2
  let U (i : ℕ) := riemannianBallOf (g i) (o i) R
  have hAU (i : ℕ) : A i ⊆ U i := riemannianBallOf_mono (g i) (o i) hR
  have hA (i : ℕ) : 0 < (μ i).real (A i) := by
    have hh := riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i)
      (by norm_num : (0 : ℝ) < 2)
    exact ENNReal.toReal_pos hh.1 hh.2
  let q (i : ℕ) := (μ i).real (U i) / (μ i).real (A i)
  have hq (i : ℕ) : 0 ≤ q i := div_nonneg (measureReal_nonneg) (hA i).le
  let δ (i : ℕ) := κ i * (q i + 1)
  have hκδ (i : ℕ) : κ i ≤ δ i := by
    dsimp only [δ]
    nlinarith [hκ i, hq i]
  let C := hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) R /
    hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) 2
  have hC : 0 < C := div_pos
    (hyperbolicRadialVolume_pos (by norm_num) (by linarith))
    (hyperbolicRadialVolume_pos (by norm_num) (by norm_num))
  have hqC : ∀ᶠ i in atTop, q i ≤ C := by
    filter_upwards [hκzero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with i hi
    have hR1 : ricciBoundedBelowOn (g i) (U i)
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) := by
      intro x hx v
      apply le_trans _ (hRic i x hx v)
      apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg (g i) x v)
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      norm_num only [one_pow]
      exact neg_le_neg hi.le
    have hh := riemannianBallOf_volume_le_hyperbolic_ratio (g i) (hg i) (o i)
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 2) hR hR1
    have hAtop := (riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i)
      (by norm_num : (0 : ℝ) < 2)).2
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAtop) hh
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le] at hreal
    exact (div_le_iff₀ (hA i)).mpr hreal
  refine ⟨δ, hκδ, ?_, ?_⟩
  · apply squeeze_zero' (Eventually.of_forall fun i => (hκ i).trans (hκδ i))
      (hqC.mono fun i hi => mul_le_mul_of_nonneg_left (add_le_add hi le_rfl) (hκ i))
    simpa only [zero_mul] using hκzero.mul_const (C + 1)
  · intro i
    refine ⟨?_, (hfi i).mono_set (hAU i), ?_⟩
    · intro x hx v
      apply le_trans _ (hRic i x (hAU i hx) v)
      apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg (g i) x v)
      exact mul_le_mul_of_nonneg_left (neg_le_neg (hκδ i)) (Nat.cast_nonneg _)
    · have hmass : (μ i).real (U i) = q i * (μ i).real (A i) := by
        dsimp only [q]
        rw [div_mul_cancel₀ _ (hA i).ne']
      calc
        _ ≤ ∫ x in U i, f i x ∂μ i := setIntegral_mono_set (hfi i)
          (Eventually.of_forall (hf i)) (Eventually.of_forall (hAU i))
        _ ≤ (κ i) ^ 2 * (μ i).real (U i) := hbound i
        _ = (κ i) ^ 2 * q i * (μ i).real (A i) := by rw [hmass]; ring
        _ ≤ (δ i) ^ 2 * (μ i).real (A i) := by
          apply mul_le_mul_of_nonneg_right _ (hA i).le
          dsimp only [δ]
          nlinarith [sq_nonneg (κ i), sq_nonneg (q i), hq i,
            mul_nonneg (sq_nonneg (κ i)) (sq_nonneg (q i)),
            mul_nonneg (sq_nonneg (κ i)) (hq i)]
end DifferentialGeometry
