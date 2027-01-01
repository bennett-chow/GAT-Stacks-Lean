/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.RiemannianPoissonDirichlet
import RicciFlow.Analysis.Estimates.BufferedGradientEnergy

/-! Buffered local Poisson testing on actual complete Riemannian members.
Local smoothness and the pointwise gradient bound derive all required source
integrability and the sharp mass-normalized energy bound. -/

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

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Buffered local smoothness and a genuine pointwise gradient bound derive
all source energy integrability and yield the exact mass-normalized Dirichlet
forcing bound, together with the positive-energy test lower bound. -/
theorem riemannian_buffered_poisson_dirichlet_test_estimates
    (M : ℕ → Type*) [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
    [∀ n, IsManifold I ∞ (M n)] [∀ n, T2Space (M n)]
    [∀ n, T2Space (TangentBundle I (M n))] [∀ n, SigmaCompactSpace (M n)]
    [∀ n, ConnectedSpace (M n)]
    (g : ∀ n, SmoothRiemannianMetric I (M n)) (hg : ∀ n, RiemannianMetricComplete (g n))
    (o : ∀ n, M n) {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (z : Y)
    {a R ρ : ℝ} (hR : 0 < R) (haR : a < R) (hRρ : R < ρ)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (F : ∀ n, riemannianClosedBallOf (g n) (o n) R → Y)
    (hbase : ∀ n, F n ⟨o n, by
      change riemannianEDistOf (g n) (o n) (o n) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩ = z)
    (hdist : ∀ n (x y : riemannianClosedBallOf (g n) (o n) R),
      |dist (F n x) (F n y) - (riemannianEDistOf (g n) (x : M n) y).toReal| ≤ δ n)
    (hdense : ∀ n y, y ∈ Metric.ball z R → ∃ x, dist (F n x) y ≤ δ n)
    (u : ∀ n, M n → ℝ)
    (hu : ∀ n, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u n) (riemannianBallOf (g n) (o n) ρ))
    (L : ℝ≥0) (hgrad : ∀ n x, x ∈ riemannianClosedBallOf (g n) (o n) R →
      Real.sqrt (normGradSqFun (g n) (u n) x) ≤ L)
    (c : ℕ → ℝ) {cLim : ℝ} (hc : Tendsto c atTop (𝓝 cLim))
    (hΔ : ∀ n x, x ∈ riemannianBallOf (g n) (o n) R →
      laplacian (LeviCivita (g n)) (g n) (u n) x = c n)
    (w : ℕ → ℝ≥0) :
    let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
    let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
    let σ (n : ℕ) := w n • (riemannianBallProbability (g n) (hg n) (o n) R hR).toFiniteMeasure
    (∀ n, Measurable (F n)) → ∀ (ν : FiniteMeasure Y),
    Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 ν) →
    ∀ (v : Lp ℝ 2 (ν : Measure Y)),
    cheegerEnergy (ν : Measure Y) v ≠ (⊤ : ℝ≥0∞) →
    (∀ᵐ y ∂(ν : Measure Y), y ∉ Metric.closedBall z a → v y = 0) →
    ((cLim * ∫ y, v y ∂(ν : Measure Y)) ^ 2 ≤
      2 * ((L : ℝ) ^ 2 * ν.mass) * (cheegerEnergy (ν : Measure Y) v).toReal) ∧
    (0 < (cheegerEnergy (ν : Measure Y) v).toReal →
      ENNReal.ofReal ((cLim * ∫ y, v y ∂(ν : Measure Y)) ^ 2 /
        (2 * (cheegerEnergy (ν : Measure Y) v).toReal)) ≤
        Filter.liminf (fun n => ENNReal.ofReal
          (∫ x : riemannianClosedBallOf (g n) (o n) R, normGradSqFun (g n) (u n) x
            ∂(σ n : Measure _))) atTop) := by
  let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
  let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
  dsimp only
  intro hFm ν hweak v hv hvsupp
  let σ (n : ℕ) :=
    w n • (riemannianBallProbability (g n) (hg n) (o n) R hR).toFiniteMeasure
  have hDU (n : ℕ) : riemannianClosedBallOf (g n) (o n) R ⊆
      riemannianBallOf (g n) (o n) ρ := by
    intro x hx
    exact hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff (hR.trans hRρ) |>.mpr hRρ)
  obtain ⟨hEi, hElim⟩ := gradient_energy_limsup_of_buffered_gradient_bound M g
    (fun n => riemannianClosedBallOf (g n) (o n) R)
    (fun n => riemannianBallOf (g n) (o n) ρ)
    (fun n => isClosed_le (continuous_riemannianEDist (g n) (o n)) continuous_const)
    (fun n => isOpen_lt (continuous_riemannianEDist (g n) (o n)) continuous_const)
    hDU u hu L hgrad σ F hFm ν hweak
  have huR (n : ℕ) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u n) (riemannianBallOf (g n) (o n) R) :=
    (hu n).mono fun x hx => by
      apply hDU n
      change riemannianEDistOf (g n) (o n) x < ENNReal.ofReal R at hx
      change riemannianEDistOf (g n) (o n) x ≤ ENNReal.ofReal R
      exact hx.le
  have htests := riemannian_poisson_dirichlet_test_estimates M g hg o z hR haR
    δ hδ hδlim F hbase hdist hdense u huR c hc hΔ w hFm ν hweak hEi v hv hvsupp
  refine ⟨?_, htests.2⟩
  have hη (η : ℝ) (hη : 0 < η) :
      (cLim * ∫ y, v y ∂(ν : Measure Y)) ^ 2 ≤
        2 * ((L : ℝ) ^ 2 * ν.mass + η) * (cheegerEnergy (ν : Measure Y) v).toReal :=
    htests.1 _ (hElim η hη)
  have ht : Tendsto (fun n : ℕ =>
      2 * ((L : ℝ) ^ 2 * ν.mass + 1 / (n + 1 : ℝ)) *
        (cheegerEnergy (ν : Measure Y) v).toReal) atTop
      (𝓝 (2 * ((L : ℝ) ^ 2 * ν.mass) * (cheegerEnergy (ν : Measure Y) v).toReal)) := by
    have hcont : ContinuousAt (fun t : ℝ =>
        2 * ((L : ℝ) ^ 2 * ν.mass + t) * (cheegerEnergy (ν : Measure Y) v).toReal) 0 := by
      fun_prop
    convert hcont.tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) using 1 <;>
      first | rfl | simp only [add_zero]
  exact le_of_tendsto_of_tendsto tendsto_const_nhds ht
    (Eventually.of_forall fun n => hη _ (by positivity))

end RicciFlow.Analysis.Elliptic
