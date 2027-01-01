/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.VolumePoissonTesting
import RicciFlow.Analysis.Estimates.SmoothSlopeEnergyRecovery
import RicciFlow.Analysis.Estimates.TangentPairingEnergy

/-! The limiting constant Poisson forcing is bounded on compact Lipschitz tests
by their local asymptotic-slope energy and a uniform source energy bound.
The test energy may vanish; no singular gradient pairing is assumed. -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology NNReal ENNReal ProbabilityTheory BoundedContinuousFunction

namespace RicciFlow.Analysis.Elliptic
open DifferentialGeometry Geometry.Operator Geometry.Connection Integral.Measure
open RicciFlow.Analysis.Estimates
open Metric
open scoped NNReal ENNReal BoundedContinuousFunction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The limiting Poisson forcing is bounded on compact Lipschitz tests by their
actual local asymptotic-slope energy and the uniform source energy bound.
Zero test energy is allowed; no singular gradient pairing is identified. -/
theorem poisson_test_forcing_sq_le_uniform_energy_mul_asymptoticSlope_energy
    (M : ℕ → Type*) [∀ n, MetricSpace (M n)] [∀ n, ProperSpace (M n)]
    [∀ n, ChartedSpace H (M n)] [∀ n, IsManifold I ∞ (M n)]
    (g : ∀ n, SmoothRiemannianMetric I (M n))
    (hmetric : ∀ n (x y : M n), edist x y = riemannianEDistOf (g n) x y)
    (o : ∀ n, M n) {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (z : Y)
    {t b B R : ℝ} (hR : 0 < R) (htb : t < b) (hbB : b < B) (hBR : B < R)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (F : ∀ n, Metric.closedBall (o n) R → Y)
    (hbase : ∀ n, F n ⟨o n, mem_closedBall_self hR.le⟩ = z)
    (hdist : ∀ n (x y : Metric.closedBall (o n) R),
      |dist (F n x) (F n y) - dist (x : M n) y| ≤ δ n)
    (hdense : ∀ n y, y ∈ Metric.ball z R → ∃ x, dist (F n x) y ≤ δ n)
    (u : ∀ n, M n → ℝ)
    (hu : ∀ n, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u n) (Metric.ball (o n) R))
    (c : ℕ → ℝ) {cLim : ℝ} (hc : Tendsto c atTop (𝓝 cLim))
    (hΔ : ∀ n x, x ∈ Metric.ball (o n) R →
      laplacian (LeviCivita (g n)) (g n) (u n) x = c n)
    (φ : Y →ᵇ ℝ) {L : ℝ≥0} (hφ : LipschitzWith L φ)
    (hsupp : tsupport φ ⊆ Metric.closedBall z t) :
    let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
    let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
    ∀ (σ : ∀ n, FiniteMeasure (Metric.closedBall (o n) R)) (d : ℕ → ℝ≥0),
    (∀ n, (σ n : Measure (Metric.closedBall (o n) R)).map Subtype.val =
      d n • (riemannianVolumeMeasure I (M n) (g n)).restrict (Metric.ball (o n) R)) →
    (∀ n, Measurable (F n)) → ∀ (ν : FiniteMeasure Y),
    Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 ν) →
    (∀ n, Integrable (fun x : Metric.closedBall (o n) R =>
      normGradSqFun (g n) (u n) x) (σ n : Measure _)) →
    ∀ C : ℝ, (∀ᶠ n in atTop,
      (∫ x : Metric.closedBall (o n) R, normGradSqFun (g n) (u n) x
        ∂(σ n : Measure _)) ≤ C) →
    (cLim * ∫ y, φ y ∂(ν : Measure Y)) ^ 2 ≤
      C * ∫ y, (asymptoticLipschitz φ y).toReal ^ 2 ∂(ν : Measure Y) := by
  let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
  let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
  dsimp only
  intro σ d hσ hFm ν hweak hEi C hbound
  obtain ⟨ψ, hψ, hψc, hψs, _, he, _, _, hGi, hGlim⟩ :=
    exists_measured_smooth_recovery_with_asymptoticSlope_energy M g hmetric o z
      hR htb hbB hBR δ hδ hδlim F hbase hdist hdense φ hφ hsupp σ d hσ hFm ν hweak
  obtain ⟨hpi, hp⟩ := tendsto_volume_observation_poisson_test_pairing M g
    (fun n => Metric.ball (o n) R) (fun n => Metric.closedBall (o n) R)
    (fun _ => isOpen_ball) (fun _ => isClosed_closedBall.measurableSet)
    u ψ hu hψ hψc hψs c hc hΔ σ d hσ F hFm ν hweak φ he
  have hpair (n : ℕ) :
      (∫ x : Metric.closedBall (o n) R,
        (g n).inner x (gradFun (g n) (u n) x) (gradFun (g n) (ψ n) x)
          ∂(σ n : Measure _)) ^ 2 ≤
      (∫ x : Metric.closedBall (o n) R, normGradSqFun (g n) (u n) x
        ∂(σ n : Measure _)) *
      ∫ x : Metric.closedBall (o n) R, normGradSqFun (g n) (ψ n) x
        ∂(σ n : Measure _) :=
    integral_grad_pairing_sq_le (I := I) (X := Metric.closedBall (o n) R)
      (g n) (σ n : Measure (Metric.closedBall (o n) R)) Subtype.val
      (u n) (ψ n) (hEi n) (hGi n) (hpi n)
  have hC : 0 ≤ C := by
    obtain ⟨n, hn⟩ := hbound.exists
    have hE0 : 0 ≤ ∫ x : Metric.closedBall (o n) R,
        normGradSqFun (g n) (u n) x ∂(σ n : Measure _) :=
      integral_nonneg (fun x => normGradSqFun_nonneg (g n) (u n) x)
    exact hE0.trans hn
  have hh := pairing_sq_le_of_energy_bounds
    (fun n => ∫ x : Metric.closedBall (o n) R, normGradSqFun (g n) (u n) x
      ∂(σ n : Measure _))
    (fun n => ∫ x : Metric.closedBall (o n) R, normGradSqFun (g n) (ψ n) x
      ∂(σ n : Measure _))
    (fun n => ∫ x : Metric.closedBall (o n) R,
      (g n).inner x (gradFun (g n) (u n) x) (gradFun (g n) (ψ n) x) ∂(σ n : Measure _))
    hC hbound (fun n => integral_nonneg (fun x => normGradSqFun_nonneg (g n) (ψ n) x))
    hp hGlim hpair
  simpa only [neg_mul, neg_sq] using hh

end RicciFlow.Analysis.Elliptic
