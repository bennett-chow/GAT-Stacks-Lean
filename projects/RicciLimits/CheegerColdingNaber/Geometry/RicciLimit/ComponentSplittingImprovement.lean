/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.ComponentSplittingGrowth
import CheegerColdingNaber.Geometry.RicciLimit.ComponentSplittingLimit
import CheegerColdingNaber.Geometry.Metric.BallGradientGramLimit
import CheegerColdingNaber.Geometry.Comparison.HessianEnergyComparison

/-! Improving splitting transformations improve the fixed reference normalization itself. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ProbabilityTheory ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian Tensor0SBundle
  Integral.Measure Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- If positive triangular splitting families on expanding original balls have
errors tending to zero and are identity at radius two, the original coordinates
themselves become splittings at every fixed positive radius and tolerance.
Local Hessian decay and propagation of the reference Gram limits are derived. -/
theorem eventually_componentSplitting_of_vanishing_normalization_errors
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (scale : ℕ → ℝ) (hs : ∀ i, 0 < scale i) (hszero : Tendsto scale atTop (𝓝 0))
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (scale i)⁻¹)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ) * scale i ^ 2))
    {k : ℕ} (v : ∀ i, Fin k → M i → ℝ)
    (hv : ∀ i a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (v i a)
      (riemannianBallOf (g i) (o i) (scale i)⁻¹))
    (hΔ : ∀ i a y, y ∈ riemannianBallOf (g i) (o i) (scale i)⁻¹ →
      laplacian (LeviCivita (g i)) (g i) (v i a) y = 0)
    (δ : ℕ → ℝ) (hδzero : Tendsto δ atTop (𝓝 0))
    (B : ℕ → ℝ → Matrix (Fin k) (Fin k) ℝ) (hB : ∀ i, B i 2 = 1)
    (hfamily : ∀ᶠ i in atTop, ∀ R ∈ Icc (2 : ℝ) (1 / (2 * scale i)),
      (B i R).IsLowerTriangular ∧ (∀ a, 0 < B i R a a) ∧
      IsComponentSplittingOnBall (g i) (fun a y => ∑ b, B i R a b * v i b y)
        (o i) R (δ i)) :
    ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      IsComponentSplittingOnBall (g i) (v i) (o i) R ε := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let cap := fun i => 1 / (2 * scale i)
  have hdouble : Tendsto (fun i => 2 * scale i) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun i => by
      exact mul_pos (by norm_num) (hs i)⟩
    simpa only [mul_zero] using tendsto_const_nhds.mul hszero
  have hcap : Tendsto cap atTop atTop := by
    simpa only [cap, Function.comp_def, one_div] using tendsto_inv_nhdsGT_zero.comp hdouble
  have hcapρ (i : ℕ) : cap i < (scale i)⁻¹ := by
    have he : cap i = (scale i)⁻¹ / 2 := by dsimp [cap]; field_simp
    rw [he]
    linarith [inv_pos.mpr (hs i)]
  let κ := fun i => ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * scale i ^ 2
  have hκ : ∀ i, 0 ≤ κ i := by intro i; dsimp [κ]; positivity
  have hκzero : Tendsto κ atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : 2 ≠ 0), mul_zero] using
      (hszero.pow 2).const_mul (((Module.finrank ℝ E - 1 : ℕ) : ℝ))
  have hgeom (R : ℝ) (_ : 0 < R) : ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) R) (-κ i) ∧
      (∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (v i a) (riemannianBallOf (g i) (o i) R)) ∧
      ∀ a y, y ∈ riemannianBallOf (g i) (o i) R →
        laplacian (LeviCivita (g i)) (g i) (v i a) y = 0 := by
    filter_upwards [hcap.eventually (eventually_ge_atTop R)] with i hi
    have hsub := riemannianBallOf_mono (g i) (o i) (hi.trans (hcapρ i).le)
    refine ⟨?_, fun a => (hv i a).mono hsub, fun a y hy => hΔ i a y (hsub hy)⟩
    intro y hy z
    have he : -κ i = -((Module.finrank ℝ E - 1 : ℕ) : ℝ) * scale i ^ 2 := by
      dsimp only [κ]
      ring
    rw [he]
    exact hRic i y (hsub hy) z
  let a : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 4
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let D := doublingConstant (Module.finrank ℝ E) a
  let α := 8 * (k : ℝ) ^ 3 * (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k) *
    D / Real.log 2
  let C := 1 + (2 : ℝ) ^ k + (k : ℝ) + ((k : ℝ) + 2) * α
  have hCδzero : Tendsto (fun i => C * δ i) atTop (𝓝 0) := by
    simpa only [mul_zero] using hδzero.const_mul C
  have hsmallzero : Tendsto (fun i => (k : ℝ) * (D * δ i)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hδzero.const_mul D).const_mul (k : ℝ)
  have hgrowth (R : ℝ) (hR : 2 ≤ R) : ∀ᶠ i in atTop,
      (∀ b y, y ∈ riemannianBallOf (g i) (o i) R →
        Real.sqrt (normGradSqFun (g i) (v i b) y) ≤ 2 * R) ∧
      ∀ b, R ^ 2 * (∫ y, normSq0S (g i) y 2 (hessTensorAt (g i) (v i b) y)
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) R]) ≤
          C * δ i * R ^ (C * δ i) := by
    filter_upwards [hcap.eventually (eventually_ge_atTop R), hfamily,
      hδzero.eventually_lt_const zero_lt_one,
      hCδzero.eventually_lt_const zero_lt_one,
      hsmallzero.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)]
      with i hi hf hδ1 hCδ1 hsmall
    have hRic' : ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (cap i))
        (-a / cap i ^ 2) := by
      have he : -a / cap i ^ 2 = -((Module.finrank ℝ E - 1 : ℕ) : ℝ) * scale i ^ 2 := by
        dsimp only [a, cap]
        field_simp
        ring
      rw [he]
      exact fun y hy z => hRic i y
        (riemannianBallOf_mono (g i) (o i) (hcapρ i).le hy) z
    have hh := componentSplitting_normalization_growth (g i) (hg i) (o i)
      hn ha (hcapρ i) hRic' (v i) (hv i) hδ1.le hsmall.le (B i) (hB i) hf ⟨hR, hi⟩
    have hp : R ^ (C * δ i) ≤ R := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ R) hCδ1.le
    refine ⟨?_, hh.2.2.2.2.2⟩
    intro b y hy
    calc
      _ ≤ (1 + C * δ i) * R ^ (C * δ i) := hh.2.2.2.1 y hy b
      _ ≤ 2 * R ^ (C * δ i) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _)
      _ ≤ 2 * R := mul_le_mul_of_nonneg_left hp (by norm_num)
  have hbound (R : ℝ) (_ : 0 < R) : ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ i in atTop,
      ∀ b y, y ∈ riemannianBallOf (g i) (o i) R →
        Real.sqrt (normGradSqFun (g i) (v i b) y) ≤ L := by
    refine ⟨2 * max 2 R, by positivity, ?_⟩
    filter_upwards [hgrowth (max 2 R) (le_max_left _ _)] with i hi
    exact fun b y hy => hi.1 b y (riemannianBallOf_mono _ _ (le_max_right _ _) hy)
  have hHess (R : ℝ) (hR : 0 < R) (b : Fin k) :
      Tendsto (fun i => ∫ y, normSq0S (g i) y 2 (hessTensorAt (g i) (v i b) y)
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) R])
        atTop (𝓝 0) := by
    let T := max (2 : ℝ) R
    have hT : 0 < T := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    let V := fun t => hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) t
    let e := fun i => C * δ i * T ^ (C * δ i) / T ^ 2
    have hezero : Tendsto e atTop (𝓝 0) := by
      have hp := (Real.continuousAt_const_rpow hT.ne').tendsto.comp hCδzero
      have ht := (hCδzero.mul hp).div_const (T ^ 2)
      simpa only [Real.rpow_zero, zero_mul, zero_div, e, Function.comp_def] using ht
    have hzero := hezero.const_mul (V T / V R)
    rw [mul_zero] at hzero
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (Eventually.of_forall fun i => integral_nonneg fun y => normSq0S_nonneg _ _ _ _)
    filter_upwards [hgrowth T (le_max_left _ _), hgeom (2 * T) (by positivity),
      hκzero.eventually_lt_const zero_lt_one] with i hi hgi hki
    have hRic1 : ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) T)
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) := by
      have hn' : (1 : ℝ) ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ Module.finrank ℝ E - 1 by omega)
      intro y hy z
      exact (mul_le_mul_of_nonneg_right (by nlinarith)
        (metric_inner_self_nonneg (g i) y z)).trans
          (hgi.1 y (riemannianBallOf_mono _ _ (by linarith : T ≤ 2 * T) hy) z)
    have henergy : (∫ y, normSq0S (g i) y 2 (hessTensorAt (g i) (v i b) y)
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) T]) ≤ e i := by
      exact (le_div_iff₀ (sq_pos_of_pos hT)).mpr (by simpa only [mul_comm] using hi.2 b)
    apply integral_cond_hessian_le_hyperbolic_ratio (g i) (hg i) (o i)
      (q := 1) (by norm_num) hR (le_max_right _ _) hRic1
      (isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const)
      ?_ (hgi.2.1 b) Subset.rfl (riemannianBallOf_mono _ _ (le_max_right _ _)) henergy
    intro y hy
    exact hy.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2 * T) |>.mpr
      (by linarith : T < 2 * T))
  have href : ∀ᶠ i in atTop, IsComponentSplittingOnBall (g i) (v i) (o i) 2 (δ i) := by
    filter_upwards [hcap.eventually (eventually_ge_atTop 2), hfamily] with i hi hf
    have hh := (hf 2 ⟨le_rfl, hi⟩).2.2
    have he : (fun b y => ∑ a, B i 2 b a * v i a y) = v i := by
      funext b y
      rw [hB i]
      simp [Matrix.one_apply]
    rwa [he] at hh
  apply eventually_componentSplitting_of_local_gram_limits M g hg o hn κ hκ hκzero
    v hgeom hbound
  intro R hR b d
  apply tendsto_ball_gradient_pairing_error_zero_of_reference_and_hessian
    M g hg o hn κ hκzero (fun i => v i b) (fun i => v i d)
    (b := 2) (by norm_num) (if b = d then 1 else 0) ?_ ?_ ?_ ?_ R hR
  · intro T hT
    filter_upwards [hgeom T hT] with i hi
    exact ⟨hi.1, hi.2.1 b, hi.2.1 d⟩
  · intro T hT
    obtain ⟨L, _, hL⟩ := hbound T hT
    refine ⟨L, ?_⟩
    filter_upwards [hL] with i hi
    exact ⟨hi b, hi d⟩
  · exact fun T hT => ⟨hHess T hT b, hHess T hT d⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hδzero
      (Eventually.of_forall fun i => integral_nonneg fun _ => abs_nonneg _)
    filter_upwards [href] with i hi
    exact (hi.real_error_bounds.1 b d).2.2
end DifferentialGeometry
