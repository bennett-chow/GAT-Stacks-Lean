/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.SublinearLaplacianVariationConditionalLimit
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Comparison.LocalLipschitzPoincareOn

/-! Sublinear almost-harmonic functions have vanishing local normalized gradient energy. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory NNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- The actual conditional mean-square oscillation of each original function
vanishes on every fixed ball. Local Ricci comparison and Poincare are applied
on the sources; harmonicity on a putative limit is not assumed. -/
theorem tendsto_lintegral_cond_mean_square_oscillation_zero_of_sublinear_laplacian_variation
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, BoundarylessManifold I (M i)]
    [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle I (M i))]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (q : ℕ → ℝ) (hq : ∀ i, 0 ≤ q i) (hqzero : Tendsto q atTop (𝓝 0))
    (A : ℝ → ℝ) (hA : ∀ R, 0 < R → 0 ≤ A R)
    (hsub : Tendsto (fun R => A R / R) atTop (𝓝 0))
    (f : ∀ i, M i → ℝ)
    (hgeom : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
      (∃ y : M i, 8 * R ≤ (riemannianEDistOf (g i) (o i) y).toReal) ∧
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (36 * R))
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q i ^ 2))) ∧
      (∃ L : ℝ≥0, ∀ x ∈ riemannianBallOf (g i) (o i) (8 * R),
        ∀ y ∈ riemannianBallOf (g i) (o i) (8 * R),
        edist (f i x) (f i y) ≤ (L : ℝ≥0∞) * riemannianEDistOf (g i) x y) ∧
      ∀ x ∈ riemannianBallOf (g i) (o i) (8 * R), |f i x| ≤ A R) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    ∀ (σ : ℝ → ∀ i, SignedMeasure (M i)),
    (∀ R i, IsFiniteMeasure (σ R i).variation) →
    (∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
      ∀ φ : C^∞⟮I, M i; ℝ⟯, HasCompactSupport (φ : M i → ℝ) →
        tsupport (φ : M i → ℝ) ⊆ riemannianBallOf (g i) (o i) (4 * R) →
        (∫ x, f i x * ΔG (g i) φ x ∂riemannianVolumeMeasure I (M i) (g i)) =
          ∫ᵛ x, φ x ∂<•σ R i) →
    (∀ R : ℝ, 0 < R → Tendsto (fun i =>
      (σ R i).variation.real (riemannianBallOf (g i) (o i) (4 * R)) /
        (riemannianVolumeMeasure I (M i) (g i)).real
          (riemannianBallOf (g i) (o i) (4 * R))) atTop (𝓝 0)) →
    ∀ r : ℝ, 0 < r → Tendsto (fun i =>
      ∫⁻ x, ‖f i x - ∫ y, f i y
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) r]‖ₑ ^ 2
          ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) r])
            atTop (𝓝 0) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro σ hσfin hσ hLap r hr
  have hgrad := tendsto_lintegral_cond_gradient_zero_of_sublinear_laplacian_variation
    M g hg o hn q hq hqzero A hA hsub f hgeom σ hσfin hσ hLap (3 * r) (by positivity)
  let C : ℝ≥0∞ := ENNReal.ofReal
    (8 * r ^ 2 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
      Real.exp ((1 : ℝ) * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r))) *
        (hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) (3 * r) /
          hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) r))
  have hbound : ∀ᶠ i in atTop,
      (∫⁻ x, ‖f i x - ∫ y, f i y
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) r]‖ₑ ^ 2
          ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) r]) ≤
      C * ∫⁻ x, ENNReal.ofReal (normGradSqFun (g i) (f i) x)
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) (3 * r)] := by
    filter_upwards [hgeom r hr,
      hqzero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with i hi hqi
    have hRic1 : ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (3 * r))
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) := by
      intro x hx v
      have hq2 : q i ^ 2 ≤ 1 := by nlinarith [hq i]
      have hcoef : (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) ≤
          (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q i ^ 2))) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
      exact (mul_le_mul_of_nonneg_right hcoef (metric_inner_self_nonneg (g i) x v)).trans
        (hi.2.1 x (riemannianBallOf_mono (g i) (o i) (by linarith : 3 * r ≤ 36 * r) hx) v)
    obtain ⟨L, hfL⟩ := hi.2.2.1
    exact lintegral_cond_enorm_sub_ball_average_sq_le_gradient_sq_lipschitzOn
      (g i) (hg i) hn (o i) (by norm_num : (0 : ℝ) ≤ 1) hr hRic1
      (fun x hx y hy => hfL x
        (riemannianBallOf_mono (g i) (o i) (by linarith : 3 * r ≤ 8 * r) hx) y
        (riemannianBallOf_mono (g i) (o i) (by linarith : 3 * r ≤ 8 * r) hy))
  have hlim := ENNReal.Tendsto.const_mul hgrad
    (Or.inr (show C ≠ ⊤ from ENNReal.ofReal_ne_top))
  rw [mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) hbound
end DifferentialGeometry
