/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.PoissonTestRecovery
import RicciFlow.Analysis.Estimates.TangentPairingEnergy

/-! Compact Lipschitz tests give quantitative lower bounds on source Poisson
energy. The original maps and normalization are retained; the denominator uses
the global Lipschitz energy bound. This is not a Mosco liminf theorem. -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology NNReal ENNReal ProbabilityTheory BoundedContinuousFunction

namespace RicciFlow.Analysis.Elliptic
open DifferentialGeometry Geometry.Operator Geometry.Connection Integral.Measure
  Geometry.Riemannian
open RicciFlow.Analysis.Estimates
open scoped ENNReal NNReal ProbabilityTheory BoundedContinuousFunction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Source Poisson energy dominates the squared limiting forcing divided by
the positive global-Lipschitz test-energy bound. -/
theorem poisson_forcing_sq_div_lipschitz_energy_le_liminf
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
    (∀ n, Integrable (fun x : riemannianClosedBallOf (g n) (o n) R =>
      normGradSqFun (g n) (u n) x) (σ n : Measure _)) →
    0 < (L : ℝ) ^ 2 * ν.mass →
    ENNReal.ofReal ((cLim * ∫ y, φ y ∂(ν : Measure Y)) ^ 2 /
      ((L : ℝ) ^ 2 * ν.mass)) ≤
      Filter.liminf (fun n => ENNReal.ofReal
        (∫ x : riemannianClosedBallOf (g n) (o n) R, normGradSqFun (g n) (u n) x
          ∂(σ n : Measure _))) atTop := by
  let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
  let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
  dsimp only
  intro hFm ν hweak hEi hden
  let σ (n : ℕ) := w n • (riemannianBallProbability (g n) (hg n) (o n) R hR).toFiniteMeasure
  obtain ⟨ψ, _, _, _, _, _, _, _, _, _, hpi, hp, hGi, hGlim⟩ :=
    exists_smooth_poisson_test_recovery M g hg o z hb hR hab hbR hra
      δ hδ hδlim F hbase hdist u hu c hc hΔ w φ hφ hφs hFm ν hweak
  have hpair (n : ℕ) :
      (∫ x : riemannianClosedBallOf (g n) (o n) R,
        (g n).inner x (gradFun (g n) (u n) x) (gradFun (g n) (ψ n) x)
          ∂(σ n : Measure _)) ^ 2 ≤
      (∫ x : riemannianClosedBallOf (g n) (o n) R, normGradSqFun (g n) (u n) x
        ∂(σ n : Measure _)) *
      ∫ x : riemannianClosedBallOf (g n) (o n) R, normGradSqFun (g n) (ψ n) x
        ∂(σ n : Measure _) :=
    integral_grad_pairing_sq_le (I := I) (X := riemannianClosedBallOf (g n) (o n) R)
      (g n) (σ n : Measure (riemannianClosedBallOf (g n) (o n) R)) Subtype.val
      (u n) (ψ n) (hEi n) (hGi n) (hpi n)
  have hh := pairing_sq_div_le_liminf_energy
    (fun n => ∫ x : riemannianClosedBallOf (g n) (o n) R, normGradSqFun (g n) (u n) x
      ∂(σ n : Measure _))
    (fun n => ∫ x : riemannianClosedBallOf (g n) (o n) R, normGradSqFun (g n) (ψ n) x
      ∂(σ n : Measure _))
    (fun n => ∫ x : riemannianClosedBallOf (g n) (o n) R,
      (g n).inner x (gradFun (g n) (u n) x) (gradFun (g n) (ψ n) x) ∂(σ n : Measure _))
    (fun n => integral_nonneg (fun x => normGradSqFun_nonneg (g n) (u n) x))
    hp hden hGlim hpair
  simpa only [neg_mul, neg_sq] using hh

end RicciFlow.Analysis.Elliptic
