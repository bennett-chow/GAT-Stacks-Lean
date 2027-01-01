/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.MeasuredPoissonTesting
import RicciFlow.Analysis.Estimates.SharpMeasuredTestRecovery

/-! Smooth compact test recovery for local Poisson solutions. Scalar recovery,
actual gradient pairings and the global Lipschitz energy bound use one witness
on the original approximation maps. This does not assert Mosco convergence. -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Elliptic
open DifferentialGeometry Geometry.Operator Geometry.Connection Integral.Measure
  Geometry.Riemannian
open RicciFlow.Analysis.Estimates
open scoped ENNReal NNReal ProbabilityTheory BoundedContinuousFunction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Compact Lipschitz limit tests have actual smooth compact source recovery
whose gradient pairings against the local Poisson solution converge to the
prescribed scalar forcing. The same witnesses retain scalar L2 convergence and
the sharp global-Lipschitz upper bound for their gradient energy. -/
theorem exists_smooth_poisson_test_recovery
    (M : ℕ → Type*) [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
    [∀ n, IsManifold I ∞ (M n)] [∀ n, T2Space (M n)]
    [∀ n, T2Space (TangentBundle I (M n))] [∀ n, SigmaCompactSpace (M n)]
    [∀ n, ConnectedSpace (M n)]
    (g : ∀ n, SmoothRiemannianMetric I (M n)) (hg : ∀ n, RiemannianMetricComplete (g n))
    (o : ∀ n, M n) {Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (z : Y)
    {r a b R : ℝ} (hb : 0 < b) (hR : 0 < R) (hab : a < b) (hbR : b < R) (hra : r < a)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (F : ∀ n, riemannianClosedBallOf (g n) (o n) R → Y)
    (hbase : ∀ n, F n ⟨o n, by
      change riemannianEDistOf (g n) (o n) (o n) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩ = z)
    (hdist : ∀ n (x y : riemannianClosedBallOf (g n) (o n) R),
      |dist (F n x) (F n y) - (riemannianEDistOf (g n) (x : M n) y).toReal| ≤ δ n)
    (u : ∀ n, M n → ℝ)
    (hu : ∀ n, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u n) (riemannianBallOf (g n) (o n) R))
    (c : ℕ → ℝ) {cLim : ℝ} (hc : Tendsto c atTop (𝓝 cLim))
    (hΔ : ∀ n x, x ∈ riemannianBallOf (g n) (o n) R →
      laplacian (LeviCivita (g n)) (g n) (u n) x = c n)
    (w : ℕ → ℝ≥0) (φ : Y →ᵇ ℝ) {L : ℝ≥0} (hφ : LipschitzWith L φ)
    (hφs : tsupport (φ : Y → ℝ) ⊆ Metric.closedBall z r) :
    let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
    let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
    let σ (n : ℕ) := w n • (riemannianBallProbability (g n) (hg n) (o n) R hR).toFiniteMeasure
    (∀ n, Measurable (F n)) → ∀ (ν : FiniteMeasure Y),
    Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 ν) →
    ∃ ψ : ∀ n, M n → ℝ,
      (∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ψ n)) ∧ (∀ n, HasCompactSupport (ψ n)) ∧
      (∀ n, tsupport (ψ n) ⊆ riemannianBallOf (g n) (o n) R) ∧
      (∀ n x, |ψ n x| ≤ ‖φ‖ + 1) ∧
      (∀ n x, normGradSqFun (g n) (ψ n) x ≤ ((L : ℝ) + 1 / ((n : ℝ) + 1)) ^ 2) ∧
      (∀ n, Integrable (fun x : riemannianClosedBallOf (g n) (o n) R =>
        (ψ n x - φ (F n x)) ^ 2) (σ n : Measure _)) ∧
      Tendsto (fun n => ∫ x : riemannianClosedBallOf (g n) (o n) R,
        (ψ n x - φ (F n x)) ^ 2 ∂(σ n : Measure _)) atTop (𝓝 0) ∧
      (∀ n, Integrable (fun x : riemannianClosedBallOf (g n) (o n) R => ψ n x ^ 2)
        (σ n : Measure _)) ∧
      Tendsto (fun n => ∫ x : riemannianClosedBallOf (g n) (o n) R, ψ n x ^ 2
        ∂(σ n : Measure _)) atTop (𝓝 (∫ y, φ y ^ 2 ∂(ν : Measure Y))) ∧
      (∀ n, Integrable (fun x : riemannianClosedBallOf (g n) (o n) R =>
        (g n).inner x (gradFun (g n) (u n) x) (gradFun (g n) (ψ n) x)) (σ n : Measure _)) ∧
      Tendsto (fun n => ∫ x : riemannianClosedBallOf (g n) (o n) R,
        (g n).inner x (gradFun (g n) (u n) x) (gradFun (g n) (ψ n) x) ∂(σ n : Measure _))
        atTop (𝓝 (-cLim * ∫ y, φ y ∂(ν : Measure Y))) ∧
      (∀ n, Integrable (fun x : riemannianClosedBallOf (g n) (o n) R =>
        normGradSqFun (g n) (ψ n) x) (σ n : Measure _)) ∧
      ∀ η > 0, ∀ᶠ n in atTop,
        (∫ x : riemannianClosedBallOf (g n) (o n) R, normGradSqFun (g n) (ψ n) x
          ∂(σ n : Measure _)) ≤ (L : ℝ) ^ 2 * ν.mass + η := by
  let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
  let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
  dsimp only
  intro hFm ν hweak
  let σ (n : ℕ) := w n • (riemannianBallProbability (g n) (hg n) (o n) R hR).toFiniteMeasure
  obtain ⟨ψ, hψ, hψc, hψs, hψB, hψG, hni, hn, hei, he, _, hGi, _, _, _, hGlim⟩ :=
    exists_measured_smooth_test_family_with_sharp_gradient_energy M g hg o z
      hb hR hab hbR δ hδ hδlim hra F hbase hdist hφ
      (C := ‖φ‖₊) (fun y => φ.norm_coe_le_norm y) hφs σ hFm ν hweak
  obtain ⟨hpi, hp⟩ := tendsto_weighted_ball_poisson_test_pairing M g hg o
    (fun _ => R) (fun _ => hR) w u ψ hu hψ hψc hψs c hc hΔ F hFm ν hweak φ he
  exact ⟨ψ, hψ, hψc, hψs, hψB, hψG, hei, he, hni, hn, hpi, hp, hGi, hGlim⟩

end RicciFlow.Analysis.Elliptic
