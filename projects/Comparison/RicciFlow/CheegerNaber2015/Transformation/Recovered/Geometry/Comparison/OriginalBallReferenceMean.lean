/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.MeasureTheory.ReferenceMeanSquare
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalVolumeRatio
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability

/-! Original ball oscillations vanish around one fixed-radius reference mean. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Local mean-square constancy on every fixed original ball gives constancy
about the same reference-ball mean on every radius. Relative volumes suffice;
no convergent subsequence of means, absolute noncollapse, or limit space is needed. -/
theorem tendsto_ball_square_error_about_reference_mean_zero
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (κ : ℕ → ℝ) (hκzero : Tendsto κ atTop (𝓝 0)) (f : ∀ i, M i → ℝ)
    (hgeom : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) R) (-κ i) ∧
      ContinuousOn (f i) (riemannianBallOf (g i) (o i) R)) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ R : ℝ, 0 < R → Tendsto (fun i => ∫⁻ x, ‖f i x - ∫ y, f i y
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) R]‖ₑ ^ 2
      ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) R])
      atTop (𝓝 0)) →
    ∀ b : ℝ, 0 < b → ∀ r : ℝ, 0 < r → Tendsto (fun i => ∫⁻ x,
      ‖f i x - ∫ y, f i y
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) b]‖ₑ ^ 2
      ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) r])
      atTop (𝓝 0) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hosc b hb r hr
  let R := max r b
  have hR : 0 < R := hr.trans_le (le_max_left _ _)
  let μ (i : ℕ) := riemannianVolumeMeasure I (M i) (g i)
  let A (i : ℕ) := riemannianBallOf (g i) (o i) r
  let B (i : ℕ) := riemannianBallOf (g i) (o i) b
  let C (i : ℕ) := riemannianBallOf (g i) (o i) R
  let DA := ENNReal.ofReal (hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) R /
    hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) r)
  let DB := ENNReal.ofReal (hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) R /
    hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) b)
  have hAC (i : ℕ) : A i ⊆ C i := riemannianBallOf_mono _ _ (le_max_left _ _)
  have hBC (i : ℕ) : B i ⊆ C i := riemannianBallOf_mono _ _ (le_max_right _ _)
  have hAm (i : ℕ) : μ i (A i) ≠ 0 ∧ μ i (A i) ≠ ⊤ :=
    riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i) hr
  have hBm (i : ℕ) : μ i (B i) ≠ 0 ∧ μ i (B i) ≠ ⊤ :=
    riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i) hb
  have hCm (i : ℕ) : μ i (C i) ≠ 0 ∧ μ i (C i) ≠ ⊤ :=
    riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i) hR
  have hbound : ∀ᶠ i in atTop,
      (∫⁻ x, ‖f i x - ∫ y, f i y ∂(μ i)[|B i]‖ₑ ^ 2 ∂(μ i)[|A i]) ≤
        2 * (DA + DB) *
          ∫⁻ x, ‖f i x - ∫ y, f i y ∂(μ i)[|C i]‖ₑ ^ 2 ∂(μ i)[|C i] := by
    filter_upwards [hgeom (3 * R) (by positivity),
      hκzero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with i hi hki
    let : IsFiniteMeasureOnCompacts (μ i) :=
      riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g i)
    have hn' : (1 : ℝ) ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ Module.finrank ℝ E - 1 by omega)
    have hRic : ricciBoundedBelowOn (g i) (C i)
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) := by
      intro x hx v
      exact (mul_le_mul_of_nonneg_right (by nlinarith)
        (metric_inner_self_nonneg (g i) x v)).trans
          (hi.1 x (riemannianBallOf_mono _ _ (by linarith) hx) v)
    have hmA : μ i (C i) ≤ DA * μ i (A i) :=
      riemannianBallOf_volume_le_hyperbolic_ratio (g i) (hg i) (o i) (by norm_num)
        hr (le_max_left _ _) hRic
    have hmB : μ i (C i) ≤ DB * μ i (B i) :=
      riemannianBallOf_volume_le_hyperbolic_ratio (g i) (hg i) (o i) (by norm_num)
        hb (le_max_right _ _) hRic
    have hK : IsCompact (riemannianClosedBallOf (g i) (o i) (2 * R)) :=
      (hg i).closedEBall_isCompact _ _
    have hKU : riemannianClosedBallOf (g i) (o i) (2 * R) ⊆
        riemannianBallOf (g i) (o i) (3 * R) := by
      intro x hx
      exact (show riemannianEDistOf (g i) (o i) x ≤ ENNReal.ofReal (2 * R) from hx).trans_lt
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr (by linarith))
    have hfint : IntegrableOn (f i) (B i) (μ i) := by
      apply ((hi.2.mono hKU).integrableOn_compact hK (μ := μ i)).mono_set
      intro x hx
      exact (show riemannianEDistOf (g i) (o i) x < ENNReal.ofReal b from hx).le.trans
        (ENNReal.ofReal_le_ofReal (by have hbR := le_max_right r b; dsimp only [R]; linarith))
    exact ProbabilityTheory.lintegral_cond_sub_reference_mean_sq_le (hAC i) (hBC i)
      (hAm i).1 (hAm i).2 (hBm i).1 (hBm i).2 (hCm i).2 hmA hmB hfint
      (∫ y, f i y ∂(μ i)[|C i])
  have hfinite : (2 : ℝ≥0∞) * (DA + DB) ≠ ⊤ := by
    apply ENNReal.mul_ne_top (by norm_num)
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  have ht := ENNReal.Tendsto.const_mul (hosc R hR) (Or.inr hfinite)
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => bot_le) hbound
end DifferentialGeometry
