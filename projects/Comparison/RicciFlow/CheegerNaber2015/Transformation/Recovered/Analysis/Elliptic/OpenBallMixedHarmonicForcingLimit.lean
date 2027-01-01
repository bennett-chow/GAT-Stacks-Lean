/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.ScaledLocalRicciCutoff
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.LocalMixedHarmonicForcingLimit
import RicciFlow.CheegerNaber2015.Laplacian.MeasureTheory.ConditionalAverage
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalVolumeRatio
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientIntegrability

/-! Original mixed harmonic forcing decay from eventual local geometric hypotheses. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ProbabilityTheory ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.Measure Geometry.Riemannian.VolumeComparison Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Open-ball first-energy oscillation suffices for actual mixed forcing decay.
Relative-volume comparison transfers the original error to the compact cutoff
buffer, without assuming that its boundary has zero measure. -/
theorem tendsto_abs_mixed_laplacian_zero_of_open_ball_energy_oscillation
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) {ρ : ℝ} (hρ : 0 < ρ)
    (κ : ℕ → ℝ) (hκ : ∀ i, 0 ≤ κ i) (hκzero : Tendsto κ atTop (𝓝 0))
    (f h : ∀ i, M i → ℝ) (c Bf Bh : ℝ) (hBf : 0 ≤ Bf) (hBh : 0 ≤ Bh)
    (hgeometry : ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (5 * ρ)) (-κ i) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) (riemannianBallOf (g i) (o i) (5 * ρ)) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (h i) (riemannianBallOf (g i) (o i) (5 * ρ)) ∧
      (∀ x ∈ riemannianBallOf (g i) (o i) (5 * ρ),
        laplacian (LeviCivita (g i)) (g i) (f i) x = 0) ∧
      (∀ x ∈ riemannianBallOf (g i) (o i) (5 * ρ),
        laplacian (LeviCivita (g i)) (g i) (h i) x = 0) ∧
      (∀ x ∈ riemannianClosedBallOf (g i) (o i) (4 * ρ),
        normGradSqFun (g i) (f i) x ≤ Bf) ∧
      (∀ x ∈ riemannianClosedBallOf (g i) (o i) (4 * ρ),
        normGradSqFun (g i) (h i) x ≤ Bh)) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal |normGradSqFun (g i) (f i) x - c|
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) (5 * ρ)])
      atTop (𝓝 0) →
    (∀ᶠ i in atTop, IntegrableOn (fun x => |laplacian (LeviCivita (g i)) (g i)
        (fun y => (g i).inner y (gradFun (g i) (f i) y) (gradFun (g i) (h i) y)) x|)
      (riemannianBallOf (g i) (o i) ρ) (riemannianVolumeMeasure I (M i) (g i))) ∧
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal |laplacian (LeviCivita (g i)) (g i)
      (fun y => (g i).inner y (gradFun (g i) (f i) y) (gradFun (g i) (h i) y)) x|
      ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) ρ])
      atTop (𝓝 0) := by
  classical
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hosc
  let μ (i : ℕ) := riemannianVolumeMeasure I (M i) (g i)
  let K (i : ℕ) := riemannianClosedBallOf (g i) (o i) (4 * ρ)
  let A (i : ℕ) := riemannianBallOf (g i) (o i) ρ
  let U (i : ℕ) := riemannianBallOf (g i) (o i) (5 * ρ)
  let V := hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) (5 * ρ) /
    hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) ρ
  let : ∀ i, IsFiniteMeasureOnCompacts (μ i) := fun i =>
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g i)
  have hK (i : ℕ) : IsCompact (K i) := (hg i).closedEBall_isCompact _ _
  have hAK (i : ℕ) : A i ⊆ K i := by
    intro x hx
    exact (show riemannianEDistOf (g i) (o i) x < ENNReal.ofReal ρ from hx).le.trans
      (ENNReal.ofReal_le_ofReal (by linarith))
  have hKU (i : ℕ) : K i ⊆ U i := by
    intro x hx
    exact (show riemannianEDistOf (g i) (o i) x ≤ ENNReal.ofReal (4 * ρ) from hx).trans_lt
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr (by linarith))
  have hAmass (i : ℕ) : μ i (A i) ≠ 0 ∧ μ i (A i) ≠ ⊤ :=
    riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i) hρ
  have hK0 (i : ℕ) : μ i (K i) ≠ 0 :=
    ne_of_gt ((pos_iff_ne_zero.mpr (hAmass i).1).trans_le (measure_mono (hAK i)))
  have hUfin (i : ℕ) : μ i (U i) ≠ ⊤ :=
    (riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i) (by positivity)).2
  have hbound : ∀ᶠ i in atTop,
      (∫⁻ x, ENNReal.ofReal |normGradSqFun (g i) (f i) x - c| ∂(μ i)[|K i]) ≤
        ENNReal.ofReal V *
          ∫⁻ x, ENNReal.ofReal |normGradSqFun (g i) (f i) x - c| ∂(μ i)[|U i] := by
    filter_upwards [hgeometry,
      hκzero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with i hi hki
    have hn' : (1 : ℝ) ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ Module.finrank ℝ E - 1 by omega)
    have hRic1 : ricciBoundedBelowOn (g i) (U i)
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) := by
      intro x hx v
      exact (mul_le_mul_of_nonneg_right (by nlinarith)
        (metric_inner_self_nonneg (g i) x v)).trans (hi.1 x hx v)
    have hm : μ i (U i) ≤ ENNReal.ofReal V * μ i (K i) :=
      (riemannianBallOf_volume_le_hyperbolic_ratio (g i) (hg i) (o i) (by norm_num)
        hρ (by linarith) hRic1).trans
        (mul_le_mul' le_rfl (measure_mono (hAK i)))
    exact ProbabilityTheory.lintegral_cond_le_of_mass_le (hKU i) (hK0 i)
      (hK i).measure_lt_top.ne (hUfin i) hm _ le_rfl
  have hscaled := ENNReal.Tendsto.const_mul hosc
    (Or.inr (show ENNReal.ofReal V ≠ ⊤ from ENNReal.ofReal_ne_top))
  rw [mul_zero] at hscaled
  have hclosed : Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      |normGradSqFun (g i) (f i) x - c| ∂(μ i)[|K i]) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscaled
      (Eventually.of_forall fun _ => bot_le) hbound
  exact tendsto_abs_mixed_laplacian_zero_of_eventually_local_harmonic
    M g hg o hn hρ κ hκ hκzero f h c Bf Bh hBf hBh hgeometry hclosed
end DifferentialGeometry
