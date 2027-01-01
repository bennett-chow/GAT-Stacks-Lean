/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.PoissonRadialEnergy
import RicciFlow.Analysis.Estimates.BufferedGradientEnergy

/-! Buffered local smoothness supplies the source integrability needed for
geometric Poisson-energy bounds and the mass-weighted gradient upper bound. -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology NNReal ENNReal ProbabilityTheory BoundedContinuousFunction
namespace RicciFlow.Analysis.Elliptic
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Riemannian Integral.Measure
open RicciFlow.Analysis.Estimates
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Buffered smoothness and an actual uniform gradient bound give both the
geometric Poisson-energy lower bound and mass-weighted upper bound. Source
energy integrability is derived on the closed observation. -/
theorem buffered_poisson_radial_energy_bounds
    (M : ℕ → Type*) [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
    [∀ n, IsManifold I ∞ (M n)] [∀ n, T2Space (M n)]
    [∀ n, T2Space (TangentBundle I (M n))] [∀ n, SigmaCompactSpace (M n)]
    [∀ n, ConnectedSpace (M n)]
    (g : ∀ n, SmoothRiemannianMetric I (M n)) (hg : ∀ n, RiemannianMetricComplete (g n))
    (o : ∀ n, M n) {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (z : Y)
    {r R ρ : ℝ} (hr : 0 < r) (hrR : r < R) (hRρ : R < ρ)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (F : ∀ n, riemannianClosedBallOf (g n) (o n) R → Y)
    (hbase : ∀ n, F n ⟨o n, by
      change riemannianEDistOf (g n) (o n) (o n) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩ = z)
    (hdist : ∀ n (x y : riemannianClosedBallOf (g n) (o n) R),
      |dist (F n x) (F n y) - (riemannianEDistOf (g n) (x : M n) y).toReal| ≤ δ n)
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
    let σ (n : ℕ) := w n •
      (riemannianBallProbability (g n) (hg n) (o n) R (hr.trans hrR)).toFiniteMeasure
    (∀ n, Measurable (F n)) → ∀ (ν : FiniteMeasure Y),
    Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 ν) →
    0 < ν.mass →
    (ENNReal.ofReal ((cLim * (ν (Metric.ball z (r / 2)) : ℝ)) ^ 2 /
      ((2 / r) ^ 2 * ν.mass)) ≤
      Filter.liminf (fun n => ENNReal.ofReal
        (∫ x : riemannianClosedBallOf (g n) (o n) R, normGradSqFun (g n) (u n) x
          ∂(σ n : Measure _))) atTop) ∧
    Filter.liminf (fun n => ENNReal.ofReal
        (∫ x : riemannianClosedBallOf (g n) (o n) R, normGradSqFun (g n) (u n) x
          ∂(σ n : Measure _))) atTop ≤ ENNReal.ofReal ((L : ℝ) ^ 2 * ν.mass) := by
  let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
  let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
  dsimp only
  intro hFm ν hweak hmass
  let σ (n : ℕ) := w n •
    (riemannianBallProbability (g n) (hg n) (o n) R (hr.trans hrR)).toFiniteMeasure
  have hi (n : ℕ) := integrable_gradient_energy_of_buffered_smoothness (g n)
    (isClosed_le (continuous_riemannianEDist (g n) (o n)) continuous_const)
    (isOpen_lt (continuous_riemannianEDist (g n) (o n)) continuous_const)
    (show riemannianClosedBallOf (g n) (o n) R ⊆ riemannianBallOf (g n) (o n) ρ from
      fun x hx => hx.trans_lt
        (ENNReal.ofReal_lt_ofReal_iff (hr.trans (hrR.trans hRρ)) |>.mpr hRρ))
    (hu n) (σ n) L (hgrad n)
  refine ⟨poisson_forcing_sq_mul_ball_mass_le_liminf_energy M g hg o z hr hrR
    δ hδ hδlim F hbase hdist u
    (fun n => (hu n).mono (riemannianBallOf_mono (g n) (o n) hRρ.le))
    c hc hΔ w hFm ν hweak (fun n => (hi n).1) hmass, ?_⟩
  have hm : Tendsto (fun n => ((σ n).mass : ℝ)) atTop (𝓝 (ν.mass : ℝ)) := by
    have hh := (NNReal.continuous_coe.tendsto ν.mass).comp hweak.mass
    simpa only [FiniteMeasure.mass, FiniteMeasure.map_apply _ (hFm _) MeasurableSet.univ,
      preimage_univ, Function.comp_def] using hh
  have hlim := ENNReal.tendsto_ofReal (hm.const_mul ((L : ℝ) ^ 2))
  rw [← hlim.liminf_eq]
  refine Filter.liminf_le_liminf (Eventually.of_forall fun n => ?_)
  exact ENNReal.ofReal_le_ofReal (hi n).2

end RicciFlow.Analysis.Elliptic
