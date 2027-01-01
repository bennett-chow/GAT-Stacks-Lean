/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.SublinearMixedHarmonicOscillation
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Comparison.OriginalBallReferenceMean

/-! Original mixed gradient pairings use one actual unit-ball mean on every radius. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Sublinear original harmonic gradient bounds imply local gradient decay and
mean-square constancy about the same actual unit-ball mean on every fixed radius.
The coefficients may vary with the source index; no limit coefficient is assumed. -/
theorem tendsto_mixed_gram_error_about_unit_mean_zero_of_sublinear_gradient_bounds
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
          ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) 1]‖ₑ ^ 2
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
  have hκzero : Tendsto κ atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : 2 ≠ 0), mul_zero] using
      (hqzero.pow 2).const_mul (((Module.finrank ℝ E - 1 : ℕ) : ℝ))
  have hlocal := tendsto_mixed_gram_gradient_and_oscillation_zero_of_sublinear_gradient_bounds
    M g hg o hn q hq hqzero G hG hsub f h c hgeom hosc
  have hwgeom (R : ℝ) (hR : 0 < R) : ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) R) (-κ i) ∧
      ContinuousOn (w i) (riemannianBallOf (g i) (o i) R) := by
    filter_upwards [hgeom R hR] with i hi
    rcases hi with ⟨_, hRic, hf, hh, _, _, _, _⟩
    have hU : IsOpen (riemannianBallOf (g i) (o i) (8 * R)) :=
      isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const
    refine ⟨?_, (contMDiffOn_inner_gradFun (g i) hU hf hh).continuousOn.mono
      (riemannianBallOf_mono _ _ (by linarith))⟩
    intro x hx v
    have he : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q i ^ 2)) = -κ i := by
      dsimp only [κ]
      ring1
    rw [← he]
    exact hRic x (riemannianBallOf_mono _ _ (by linarith) hx) v
  have hcommon := tendsto_ball_square_error_about_reference_mean_zero
    M g hg o hn κ hκzero w hwgeom (fun R hR => (hlocal R hR).2)
  intro r hr
  exact ⟨(hlocal r hr).1, hcommon 1 (by norm_num) r hr⟩
end DifferentialGeometry
