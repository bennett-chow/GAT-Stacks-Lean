/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.BallGradientGramOscillation
import CheegerColdingNaber.Geometry.Metric.GradientIntegrability
import CheegerColdingNaber.Geometry.Measure.BallProbability

/-! Vanishing original Hessian energies propagate one reference-ball Gram limit. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ProbabilityTheory ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian Tensor0SBundle
  Integral.Measure Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- A gradient-pairing limit on one fixed positive reference ball propagates
to every fixed positive ball when the actual local Hessian energies vanish.
Local gradient bounds and asymptotically nonnegative Ricci curvature suffice;
neither harmonicity, absolute noncollapse nor a limit space is required. -/
theorem tendsto_ball_gradient_pairing_error_zero_of_reference_and_hessian
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (κ : ℕ → ℝ) (hκzero : Tendsto κ atTop (𝓝 0))
    (f h : ∀ i, M i → ℝ) {b : ℝ} (hb : 0 < b) (c : ℝ)
    (hgeom : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) R) (-κ i) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) (riemannianBallOf (g i) (o i) R) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (h i) (riemannianBallOf (g i) (o i) R))
    (hbound : ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ᶠ i in atTop,
      (∀ y ∈ riemannianBallOf (g i) (o i) R,
        Real.sqrt (normGradSqFun (g i) (f i) y) ≤ C) ∧
      (∀ y ∈ riemannianBallOf (g i) (o i) R,
        Real.sqrt (normGradSqFun (g i) (h i) y) ≤ C)) :
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    (∀ R : ℝ, 0 < R →
      Tendsto (fun i => ∫ y, normSq0S (g i) y 2 (hessTensorAt (g i) (f i) y)
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) R])
        atTop (𝓝 0) ∧
      Tendsto (fun i => ∫ y, normSq0S (g i) y 2 (hessTensorAt (g i) (h i) y)
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) R])
        atTop (𝓝 0)) →
    Tendsto (fun i => ∫ y,
      |(g i).inner y (gradFun (g i) (f i) y) (gradFun (g i) (h i) y) - c|
      ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) b])
      atTop (𝓝 0) →
    ∀ R : ℝ, 0 < R → Tendsto (fun i => ∫⁻ y, ENNReal.ofReal
      |(g i).inner y (gradFun (g i) (f i) y) (gradFun (g i) (h i) y) - c|
      ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) R])
      atTop (𝓝 0) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hH href R hR
  let T := max R b
  have hT : 0 < T := hR.trans_le (le_max_left _ _)
  let vol := fun i => riemannianVolumeMeasure I (M i) (g i)
  let ball := fun i r => riemannianBallOf (g i) (o i) r
  let w := fun i y => (g i).inner y (gradFun (g i) (f i) y) (gradFun (g i) (h i) y)
  let Hf := fun i => ∫ y, normSq0S (g i) y 2 (hessTensorAt (g i) (f i) y)
    ∂(vol i)[|ball i (3 * T)]
  let Hh := fun i => ∫ y, normSq0S (g i) y 2 (hessTensorAt (g i) (h i) y)
    ∂(vol i)[|ball i (3 * T)]
  let e := fun i => Real.sqrt (T ^ 2 * (Hf i + Hh i))
  have hHf (i : ℕ) : 0 ≤ Hf i := integral_nonneg fun y => normSq0S_nonneg _ _ _ _
  have hHh (i : ℕ) : 0 ≤ Hh i := integral_nonneg fun y => normSq0S_nonneg _ _ _ _
  have he (i : ℕ) : e i ^ 2 = T ^ 2 * (Hf i + Hh i) :=
    Real.sq_sqrt (mul_nonneg (sq_nonneg _) (add_nonneg (hHf i) (hHh i)))
  have hezero : Tendsto e atTop (𝓝 0) := by
    have ht := (((hH (3 * T) (by positivity)).1.add
      (hH (3 * T) (by positivity)).2).const_mul (T ^ 2)).sqrt
    simpa only [zero_add, mul_zero, Real.sqrt_zero] using ht
  obtain ⟨C, hCb⟩ := hbound (3 * T) (by positivity)
  let V := fun t => hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) t
  let D := V T / V R
  let P := (1 + V T / V b) *
    (8 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
      Real.exp (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * T))) *
      (V (3 * T) / V T) * C)
  let ref := fun i => ∫ y, |w i y - c| ∂(vol i)[|ball i b]
  have hD : 0 ≤ D := div_nonneg
    (hyperbolicRadialVolume_pos (by norm_num) hT).le
    (hyperbolicRadialVolume_pos (by norm_num) hR).le
  have hzero : Tendsto (fun i => ENNReal.ofReal (D * (ref i + P * e i)))
      atTop (𝓝 0) := by
    have ht := ENNReal.tendsto_ofReal ((href.add (hezero.const_mul P)).const_mul D)
    simpa only [mul_zero, zero_add, ENNReal.ofReal_zero] using ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hgeom (4 * T) (by positivity), hCb,
    hκzero.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with i hi hCi hki
  let : IsFiniteMeasureOnCompacts (vol i) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g i)
  have hopen (r : ℝ) : IsOpen (ball i r) :=
    isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const
  have hRic : ricciBoundedBelowOn (g i) (ball i (3 * T))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) := by
    have hn' : (1 : ℝ) ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ Module.finrank ℝ E - 1 by omega)
    intro y hy z
    exact (mul_le_mul_of_nonneg_right (by nlinarith)
      (metric_inner_self_nonneg (g i) y z)).trans
        (hi.1 y (riemannianBallOf_mono _ _ (by linarith) hy) z)
  have hEf : T ^ 2 * Hf i ≤ e i ^ 2 := by
    rw [he]
    nlinarith [mul_nonneg (sq_nonneg T) (hHh i)]
  have hEh : T ^ 2 * Hh i ≤ e i ^ 2 := by
    rw [he]
    nlinarith [mul_nonneg (sq_nonneg T) (hHf i)]
  have hbig : (∫ y, |w i y - c| ∂(vol i)[|ball i T]) ≤ ref i + P * e i := by
    have hh := integral_cond_abs_gradient_pairing_sub_le_small_ball_error
      (g i) (hg i) hn (o i) (q := 1) (ρ := 4 * T)
      (by norm_num) hb (le_max_right _ _) (by linarith) (Real.sqrt_nonneg _)
      hRic hi.2.1 hi.2.2 hCi.1 hCi.2 hEf hEh (c := c)
    simpa only [w, vol, ball, ref, P, V, one_mul, mul_assoc] using hh
  have hKU : riemannianClosedBallOf (g i) (o i) T ⊆ ball i (4 * T) := by
    intro y hy
    exact hy.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 4 * T) |>.mpr
      (by linarith : T < 4 * T))
  have hTK : ball i T ⊆ riemannianClosedBallOf (g i) (o i) T := by
    intro y hy
    change riemannianEDistOf (g i) (o i) y < ENNReal.ofReal T at hy
    exact hy.le
  have hint : Integrable (w i) (vol i)[|ball i T] := by
    have hh := integrableOn_inner_gradFun_of_contMDiffOn (g i) (hopen (4 * T))
      ((hg i).closedEBall_isCompact (o i) T) hKU hTK
      (hi.2.1.of_le (by simp)) (hi.2.2.of_le (by simp)) (μ := vol i)
    simpa only [ProbabilityTheory.cond, Measure.restrict_apply_univ] using hh.to_average
  have hmass := riemannianBallOf_volume_le_hyperbolic_ratio (g i) (hg i) (o i)
    (q := 1) (by norm_num) hR (le_max_left _ _)
    (fun y hy => hRic y (riemannianBallOf_mono _ _ (by linarith : T ≤ 3 * T) hy))
  have hmR := riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i) hR
  have hmT := riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i) hT
  let : IsProbabilityMeasure (vol i)[|ball i T] :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hmT.1 hmT.2
  have hsub : ball i R ⊆ ball i T := riemannianBallOf_mono _ _ (le_max_left _ _)
  have hcond := ProbabilityTheory.cond_le_smul_cond_of_mass_le
    hsub hmR.1 hmR.2 hmT.2 hmass
  have herrT : Integrable (fun y => |w i y - c|) (vol i)[|ball i T] :=
    (hint.sub (integrable_const c)).abs
  have herrR : Integrable (fun y => |w i y - c|) (vol i)[|ball i R] :=
    (herrT.smul_measure ENNReal.ofReal_ne_top).mono_measure hcond
  rw [← ofReal_integral_eq_lintegral_ofReal herrR
    (Eventually.of_forall fun _ => abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  exact ProbabilityTheory.integral_cond_le_of_mass_le hsub hmR.1 hmR.2 hmT.2 hD
    hmass (fun y => |w i y - c|) (fun _ => abs_nonneg _) herrT hbig
end DifferentialGeometry
