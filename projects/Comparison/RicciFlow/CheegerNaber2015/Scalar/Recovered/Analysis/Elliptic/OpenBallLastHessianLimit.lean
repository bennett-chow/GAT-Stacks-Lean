/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.LocalRicciLastHessianLimit
import RicciFlow.CheegerNaber2015.Laplacian.MeasureTheory.ConditionalAverage

/-! Eventual original harmonic data and open-ball unit-energy limits force Hessian decay. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ProbabilityTheory ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.Measure Geometry.Riemannian.VolumeComparison Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Eventual smooth harmonicity and Ricci control on the original open five-ball,
together with unit gradient-energy error tending to zero there, imply actual
Hessian L2 decay on the original one-ball. Closed-ball error and cutoffs are
constructed internally using relative volume; no noncollapse is required. -/
theorem tendsto_hessian_zero_of_eventual_open_ball_gradient_oscillation
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) {ρ : ℝ} (hρ : 0 < ρ)
    (κ : ℕ → ℝ) (hκ : ∀ i, 0 ≤ κ i) (hκzero : Tendsto κ atTop (𝓝 0))
    (u : ∀ i, M i → ℝ)
    (hgeom : ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (5 * ρ)) (-κ i) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i) (riemannianBallOf (g i) (o i) (5 * ρ)) ∧
      ∀ x ∈ riemannianBallOf (g i) (o i) (5 * ρ),
        laplacian (LeviCivita (g i)) (g i) (u i) x = 0) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      |(g i).inner x (gradFun (g i) (u i) x) (gradFun (g i) (u i) x) - 1|
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) (5 * ρ)])
      atTop (𝓝 0) →
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (normSq0S (g i) x 2 (hessTensorAt (g i) (u i) x))
      ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) ρ]) atTop (𝓝 0) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hosc
  let μ (i : ℕ) := riemannianVolumeMeasure I (M i) (g i)
  let K (i : ℕ) := riemannianClosedBallOf (g i) (o i) (4 * ρ)
  let B (i : ℕ) := riemannianBallOf (g i) (o i) (4 * ρ)
  let U (i : ℕ) := riemannianBallOf (g i) (o i) (5 * ρ)
  let err (i : ℕ) (x : M i) := ENNReal.ofReal
    |(g i).inner x (gradFun (g i) (u i) x) (gradFun (g i) (u i) x) - 1|
  let D := ENNReal.ofReal (hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) (5 * ρ) /
    hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) (4 * ρ))
  have hBK (i : ℕ) : B i ⊆ K i := by
    intro x hx
    exact (show riemannianEDistOf (g i) (o i) x < ENNReal.ofReal (4 * ρ) from hx).le
  have hKU (i : ℕ) : K i ⊆ U i := by
    intro x hx
    exact (show riemannianEDistOf (g i) (o i) x ≤ ENNReal.ofReal (4 * ρ) from hx).trans_lt
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr (by linarith))
  have hb : ∀ᶠ i in atTop,
      (∫⁻ x, err i x ∂(μ i)[|K i]) ≤ D * ∫⁻ x, err i x ∂(μ i)[|U i] := by
    filter_upwards [hgeom,
      hκzero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with i hi hki
    let : IsFiniteMeasureOnCompacts (μ i) :=
      riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g i)
    have hB := riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i)
      (by positivity : 0 < 4 * ρ)
    have hU := riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i)
      (by positivity : 0 < 5 * ρ)
    have hK0 : μ i (K i) ≠ 0 :=
      ne_of_gt ((pos_iff_ne_zero.mpr hB.1).trans_le (measure_mono (hBK i)))
    have hKfin : μ i (K i) ≠ ⊤ :=
      ((hg i).closedEBall_isCompact (o i) (4 * ρ)).measure_lt_top.ne
    have hn' : (1 : ℝ) ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ Module.finrank ℝ E - 1 by omega)
    have hRic : ricciBoundedBelowOn (g i) (U i)
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) := by
      intro x hx v
      exact (mul_le_mul_of_nonneg_right (by nlinarith)
        (metric_inner_self_nonneg (g i) x v)).trans (hi.1 x hx v)
    have hmass : μ i (U i) ≤ D * μ i (K i) :=
      (riemannianBallOf_volume_le_hyperbolic_ratio (g i) (hg i) (o i)
        (by norm_num) (by positivity : 0 < 4 * ρ) (by linarith) hRic).trans
          (mul_le_mul_right (show μ i (B i) ≤ μ i (K i) from measure_mono (hBK i)) D)
    exact ProbabilityTheory.lintegral_cond_le_of_mass_le
      (hKU i) hK0 hKfin hU.2 hmass (err i) le_rfl
  have ht := ENNReal.Tendsto.const_mul hosc
    (Or.inr (ENNReal.ofReal_ne_top : D ≠ ⊤))
  rw [mul_zero] at ht
  have hclosed : Tendsto (fun i => ∫⁻ x, err i x ∂(μ i)[|K i]) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => bot_le) hb
  obtain ⟨N, hN⟩ := eventually_atTop.mp hgeom
  have hd (i : ℕ) := hN (i + N) (Nat.le_add_left N i)
  apply (tendsto_add_atTop_iff_nat N).mp
  exact tendsto_hessian_zero_of_local_ricci_gradient_oscillation
    (fun i => M (i + N)) (fun i => g (i + N)) (fun i => hg (i + N))
    (fun i => o (i + N)) hn hρ (fun i => κ (i + N)) (fun i => hκ (i + N))
    ((tendsto_add_atTop_iff_nat N).mpr hκzero) (fun i => (hd i).1)
    (fun i => u (i + N)) (fun i => (hd i).2.1) (fun i => (hd i).2.2)
    ((tendsto_add_atTop_iff_nat N).mpr hclosed)
end DifferentialGeometry
