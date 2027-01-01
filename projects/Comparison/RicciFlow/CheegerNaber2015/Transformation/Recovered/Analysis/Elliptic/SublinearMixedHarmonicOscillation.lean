/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.OpenBallMixedHarmonicForcingLimit
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.SublinearLaplacianMeanOscillation
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.BoundedGradientGramIntegrability

/-! Original mixed harmonic gradient pairings become constant in local mean square. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Sublinear growth of the product of the original gradient bounds, actual
exterior points and first-coordinate energy oscillation imply local mixed-Gram
constancy in mean square. The mixed Laplacian defect is derived internally;
no last-coordinate Hessian decay or harmonic limiting function is assumed. -/
theorem tendsto_mixed_gram_gradient_and_oscillation_zero_of_sublinear_gradient_bounds
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, BoundarylessManifold I (M i)]
    [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle I (M i))]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (q : ℕ → ℝ) (hq : ∀ i, 0 ≤ q i) (hqzero : Tendsto q atTop (𝓝 0))
    (G : ℝ → ℝ) (hG : ∀ R, 0 < R → 0 ≤ G R)
    (hsub : Tendsto (fun R => (G R) ^ 2 / R) atTop (𝓝 0))
    (f h : ∀ i, M i → ℝ) (c : ℝ)
    (hgeom : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
      (∃ y : M i, 8 * R ≤ (riemannianEDistOf (g i) (o i) y).toReal) ∧
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (36 * R))
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q i ^ 2))) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) (riemannianBallOf (g i) (o i) (8 * R)) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (h i) (riemannianBallOf (g i) (o i) (8 * R)) ∧
      (∀ x ∈ riemannianBallOf (g i) (o i) (8 * R),
        laplacian (LeviCivita (g i)) (g i) (f i) x = 0) ∧
      (∀ x ∈ riemannianBallOf (g i) (o i) (8 * R),
        laplacian (LeviCivita (g i)) (g i) (h i) x = 0) ∧
      (∀ x ∈ riemannianBallOf (g i) (o i) (8 * R),
        normGradSqFun (g i) (f i) x ≤ (G R) ^ 2) ∧
      (∀ x ∈ riemannianBallOf (g i) (o i) (8 * R),
        normGradSqFun (g i) (h i) x ≤ (G R) ^ 2)) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    let w := fun i x => (g i).inner x (gradFun (g i) (f i) x) (gradFun (g i) (h i) x)
    (∀ R : ℝ, 0 < R → Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      |normGradSqFun (g i) (f i) x - c|
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) R])
      atTop (𝓝 0)) →
    ∀ r : ℝ, 0 < r →
      Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (normGradSqFun (g i) (w i) x)
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) r])
        atTop (𝓝 0) ∧
      Tendsto (fun i => ∫⁻ x, ‖w i x - ∫ y, w i y
          ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) r]‖ₑ ^ 2
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) r])
        atTop (𝓝 0) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hosc
  let w (i : ℕ) (x : M i) :=
    (g i).inner x (gradFun (g i) (f i) x) (gradFun (g i) (h i) x)
  let κ (i : ℕ) := ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q i ^ 2
  have hκ (i : ℕ) : 0 ≤ κ i := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hκzero : Tendsto κ atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : 2 ≠ 0), mul_zero] using
      (hqzero.pow 2).const_mul (((Module.finrank ℝ E - 1 : ℕ) : ℝ))
  have hwgeom (R : ℝ) (hR : 0 < R) : ∀ᶠ i in atTop,
      (∃ y : M i, 8 * R ≤ (riemannianEDistOf (g i) (o i) y).toReal) ∧
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (36 * R))
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q i ^ 2))) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (w i) (riemannianBallOf (g i) (o i) (8 * R)) ∧
      ∀ x ∈ riemannianBallOf (g i) (o i) (8 * R), |w i x| ≤ (G R) ^ 2 := by
    filter_upwards [hgeom R hR] with i hi
    rcases hi with ⟨ha, hRic, hf, hh, _, _, hfb, hhb⟩
    have hU : IsOpen (riemannianBallOf (g i) (o i) (8 * R)) :=
      isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const
    refine ⟨ha, hRic, contMDiffOn_inner_gradFun (g i) hU hf hh, ?_⟩
    intro x hx
    have hfs : Real.sqrt (normGradSqFun (g i) (f i) x) ≤ G R :=
      (Real.sqrt_le_iff).mpr ⟨hG R hR, hfb x hx⟩
    have hhs : Real.sqrt (normGradSqFun (g i) (h i) x) ≤ G R :=
      (Real.sqrt_le_iff).mpr ⟨hG R hR, hhb x hx⟩
    have hb := (abs_inner_le_sqrt_mul_sqrt (g i) x
      (gradFun (g i) (f i) x) (gradFun (g i) (h i) x)).trans
        (mul_le_mul hfs hhs (Real.sqrt_nonneg _) (hG R hR))
    simpa only [pow_two] using hb
  have hforcing (R : ℝ) (hR : 0 < R) : Tendsto (fun i => ∫⁻ x,
      ENNReal.ofReal |laplacian (LeviCivita (g i)) (g i) (w i) x|
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) (4 * R)])
      atTop (𝓝 0) := by
    have hlocal : ∀ᶠ i in atTop,
        ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (5 * (4 * R))) (-κ i) ∧
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) (riemannianBallOf (g i) (o i) (5 * (4 * R))) ∧
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (h i) (riemannianBallOf (g i) (o i) (5 * (4 * R))) ∧
        (∀ x ∈ riemannianBallOf (g i) (o i) (5 * (4 * R)),
          laplacian (LeviCivita (g i)) (g i) (f i) x = 0) ∧
        (∀ x ∈ riemannianBallOf (g i) (o i) (5 * (4 * R)),
          laplacian (LeviCivita (g i)) (g i) (h i) x = 0) ∧
        (∀ x ∈ riemannianClosedBallOf (g i) (o i) (4 * (4 * R)),
          normGradSqFun (g i) (f i) x ≤ (G (3 * R)) ^ 2) ∧
        (∀ x ∈ riemannianClosedBallOf (g i) (o i) (4 * (4 * R)),
          normGradSqFun (g i) (h i) x ≤ (G (3 * R)) ^ 2) := by
      filter_upwards [hgeom (3 * R) (by positivity)] with i hi
      rcases hi with ⟨_, hRic, hf, hh, hfh, hhh, hfb, hhb⟩
      have hUV : riemannianBallOf (g i) (o i) (5 * (4 * R)) ⊆
          riemannianBallOf (g i) (o i) (8 * (3 * R)) :=
        riemannianBallOf_mono _ _ (by linarith)
      have hKV : riemannianClosedBallOf (g i) (o i) (4 * (4 * R)) ⊆
          riemannianBallOf (g i) (o i) (8 * (3 * R)) := by
        intro x hx
        exact (show riemannianEDistOf (g i) (o i) x ≤
          ENNReal.ofReal (4 * (4 * R)) from hx).trans_lt
            (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr (by linarith))
      refine ⟨?_, hf.mono hUV, hh.mono hUV, fun x hx => hfh x (hUV hx),
        fun x hx => hhh x (hUV hx), fun x hx => hfb x (hKV hx), fun x hx => hhb x (hKV hx)⟩
      intro x hx v
      have hc : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q i ^ 2)) = -κ i := by
        dsimp only [κ]
        ring
      rw [← hc]
      exact hRic x (riemannianBallOf_mono _ _ (by linarith) hx) v
    exact (tendsto_abs_mixed_laplacian_zero_of_open_ball_energy_oscillation
      M g hg o hn (by positivity : 0 < 4 * R) κ hκ hκzero f h c
      ((G (3 * R)) ^ 2) ((G (3 * R)) ^ 2) (sq_nonneg _) (sq_nonneg _) hlocal
      (hosc (5 * (4 * R)) (by positivity))).2
  intro r hr
  exact ⟨tendsto_lintegral_cond_gradient_zero_of_sublinear_laplacian_defect
    M g hg o hn q hq hqzero (fun R => (G R) ^ 2) (fun R _ => sq_nonneg _) hsub w
      hwgeom hforcing r hr,
    tendsto_lintegral_cond_mean_square_oscillation_zero_of_sublinear_laplacian_defect
      M g hg o hn q hq hqzero (fun R => (G R) ^ 2) (fun R _ => sq_nonneg _) hsub w
        hwgeom hforcing r hr⟩
end DifferentialGeometry
