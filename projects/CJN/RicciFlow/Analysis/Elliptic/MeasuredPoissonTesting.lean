/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.WeightedPoissonTesting
import RicciFlow.MeasureTheory.Integral.ScalarL2Approximation

/-! Convergence of actual source gradient pairings from local Poisson equations
and scalar recovery on the same measured approximation maps. No singular weak
gradient identification is assumed or concluded. -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Elliptic
open DifferentialGeometry Geometry.Operator Geometry.Connection Integral.Measure
  Geometry.Riemannian
open scoped ENNReal NNReal ProbabilityTheory BoundedContinuousFunction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Source gradient pairings with actual smooth compact recovered tests have
the limit prescribed by the local Poisson equation. The scalar L2 error uses
the same maps as weak convergence of the actual weighted ball observations.
Identification with a singular-limit gradient pairing is a separate question. -/
theorem tendsto_weighted_ball_poisson_test_pairing
    (M : ℕ → Type*) [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
    [∀ n, IsManifold I ∞ (M n)] [∀ n, T2Space (M n)]
    [∀ n, T2Space (TangentBundle I (M n))] [∀ n, SigmaCompactSpace (M n)]
    (g : ∀ n, SmoothRiemannianMetric I (M n)) (hg : ∀ n, RiemannianMetricComplete (g n))
    (o : ∀ n, M n) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (w : ℕ → ℝ≥0)
    (u ψ : ∀ n, M n → ℝ)
    (hu : ∀ n, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u n) (riemannianBallOf (g n) (o n) (r n)))
    (hψ : ∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ψ n)) (hψc : ∀ n, HasCompactSupport (ψ n))
    (hs : ∀ n, tsupport (ψ n) ⊆ riemannianBallOf (g n) (o n) (r n))
    (c : ℕ → ℝ) {cLim : ℝ} (hc : Tendsto c atTop (𝓝 cLim))
    (hΔ : ∀ n x, x ∈ riemannianBallOf (g n) (o n) (r n) →
      laplacian (LeviCivita (g n)) (g n) (u n) x = c n)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] :
    let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
    let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
    let σ (n : ℕ) :=
      w n • (riemannianBallProbability (g n) (hg n) (o n) (r n) (hr n)).toFiniteMeasure
    ∀ (F : ∀ n, riemannianClosedBallOf (g n) (o n) (r n) → Y) (_ : ∀ n, Measurable (F n))
      (ν : FiniteMeasure Y), Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 ν) →
    ∀ φ : Y →ᵇ ℝ,
    Tendsto (fun n => ∫ x : riemannianClosedBallOf (g n) (o n) (r n),
      (ψ n x - φ (F n x)) ^ 2 ∂(σ n : Measure _)) atTop (𝓝 0) →
    (∀ n, Integrable (fun x : riemannianClosedBallOf (g n) (o n) (r n) =>
      (g n).inner x (gradFun (g n) (u n) x) (gradFun (g n) (ψ n) x)) (σ n : Measure _)) ∧
    Tendsto (fun n => ∫ x : riemannianClosedBallOf (g n) (o n) (r n),
      (g n).inner x (gradFun (g n) (u n) x) (gradFun (g n) (ψ n) x) ∂(σ n : Measure _))
      atTop (𝓝 (-cLim * ∫ y, φ y ∂(ν : Measure Y))) := by
  let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
  let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
  dsimp only
  intro F hFm ν hweak φ herr
  let σ (n : ℕ) :=
    w n • (riemannianBallProbability (g n) (hg n) (o n) (r n) (hr n)).toFiniteMeasure
  have hid (n : ℕ) := weighted_ball_poisson_test_identity (g n) (hg n) (o n) (hr n)
    (w n) (hu n) (hψ n) (hψc n) (hs n) (hΔ n)
  have hmem (n : ℕ) : MemLp
      (fun x : riemannianClosedBallOf (g n) (o n) (r n) => ψ n x) 2 (σ n : Measure _) := by
    obtain ⟨B, hB⟩ := (hψ n).continuous.bounded_above_of_compact_support (hψc n)
    apply MemLp.of_bound
      (((hψ n).continuous.comp continuous_subtype_val).measurable.aestronglyMeasurable) B
    exact Eventually.of_forall fun x => hB x
  have hmean := (FiniteMeasure.tendsto_integral_mul_test_of_sq_error σ F hFm hweak
    φ 1 (fun n x => ψ n x) hmem herr).2
  simp only [BoundedContinuousFunction.coe_one, Pi.one_apply, mul_one] at hmean
  refine ⟨fun n => (hid n).1, ?_⟩
  have heq (n : ℕ) :
      (∫ x : riemannianClosedBallOf (g n) (o n) (r n),
        (g n).inner x (gradFun (g n) (u n) x) (gradFun (g n) (ψ n) x)
          ∂(σ n : Measure _)) =
      -c n * ∫ x : riemannianClosedBallOf (g n) (o n) (r n), ψ n x ∂(σ n : Measure _) :=
    (hid n).2
  convert hc.neg.mul hmean using 1
  funext n
  exact heq n

end RicciFlow.Analysis.Elliptic
