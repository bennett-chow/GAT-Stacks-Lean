/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.RicciLimitScalarConvergence
import RicciFlow.Analysis.Estimates.ObservedScalarEnergy

/-! Finite canonical energy and buffered slope bounds for the actual Ricci-limit
scalar compactness witness. The original subsequence, maps, normalization and
strong scalar convergence are unchanged. This is a bound from buffered gradient
control, not the sharp varying-energy lower bound. -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology NNReal ENNReal ProbabilityTheory BoundedContinuousFunction
namespace RicciFlow.Analysis.Estimates
open Bundle Manifold
open scoped Manifold ContDiff ENNReal ProbabilityTheory
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Integral.Measure
open Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- The actual scalar compactness witness belongs to the finite Cheeger-energy
domain on each selected observation and has the buffered canonical slope bound.
All original maps, normalization, scalar L2 convergence and graph laws are retained. -/
theorem exists_normalized_riemannian_exhaustion_with_scalar_energy
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {q : ℝ} (hq : 0 ≤ q) (R : ℕ → ℝ) (hR : ∀ m, 1 < R m) (hmono : StrictMono R)
    (hRtop : Tendsto R atTop atTop)
    (hRic : ∀ i, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (ρ : ℕ → ℝ) (hρ : ∀ m, 3 * R m < ρ m)
    (f : ∀ i, M i → ℝ) (L C : ℕ → ℝ≥0)
    (hf : ∀ m i, ContMDiffOn I 𝓘(ℝ, ℝ) 1 (f i) (riemannianBallOf (g i) (o i) (ρ m)))
    (hgrad : ∀ m i x, x ∈ riemannianBallOf (g i) (o i) (ρ m) →
      Real.sqrt (normGradSqFun (g i) (f i) x) ≤ L m)
    (hbound : ∀ m i x, x ∈ riemannianClosedBallOf (g i) (o i) (R m) → |f i x| ≤ C m) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Y : Type) (_ : MetricSpace Y) (_ : ProperSpace Y),
        let : MeasurableSpace Y := borel Y
        let : BorelSpace Y := ⟨rfl⟩
        ∃ (b : Y) (ν : Measure Y) (νR : ℕ → FiniteMeasure Y)
          (F : ∀ m n, riemannianClosedBallOf (g (φ n)) (o (φ n)) (R m) → Y)
          (δ ε : ℕ → ℕ → ℝ) (u : Y → ℝ),
          IsLocallyFiniteMeasure ν ∧ ν.support = univ ∧ ν (ball b 1) = 1 ∧
          (∀ m, (νR m : Measure Y) = ν.restrict (ball b (R m))) ∧
          (∀ m n, Measurable (F m n)) ∧
          (∀ m n, F m n ⟨o (φ n), by
            change riemannianEDistOf (g (φ n)) (o (φ n)) (o (φ n)) ≤ ENNReal.ofReal (R m)
            rw [riemannianEDistOf_self]; exact bot_le⟩ = b) ∧
          (∀ m n, 0 < δ m n) ∧ (∀ m, Tendsto (δ m) atTop (𝓝 0)) ∧
          (∀ m n x, F m n x ∈ closedBall b (R m)) ∧
          (∀ m n x y, |dist (F m n x) (F m n y) -
            (riemannianEDistOf (g (φ n)) (x : M (φ n)) (y : M (φ n))).toReal| ≤
              2 * δ m n) ∧
          (∀ m n z, z ∈ ball b (R m) → ∃ x, dist (F m n x) z ≤ 2 * δ m n) ∧
          (∀ m, Tendsto (ε m) atTop (𝓝 0)) ∧
          (∀ m n x, dist (F m n x) (F (m + 1) n (Set.inclusion
            (show riemannianClosedBallOf (g (φ n)) (o (φ n)) (R m) ⊆
              riemannianClosedBallOf (g (φ n)) (o (φ n)) (R (m + 1)) from
              fun _ hx => hx.trans
                (ENNReal.ofReal_le_ofReal (hmono.monotone (Nat.le_succ m)))) x)) ≤ ε m n) ∧
          (∀ m, Tendsto (fun n =>
            (riemannianVolumeMeasure I (M (φ n)) (g (φ n))
              (riemannianBallOf (g (φ n)) (o (φ n)) (R m)) /
              riemannianVolumeMeasure I (M (φ n)) (g (φ n))
                (riemannianBallOf (g (φ n)) (o (φ n)) 1)).toNNReal •
              ((riemannianBallProbability (g (φ n)) (hg (φ n)) (o (φ n)) (R m)
                (zero_lt_one.trans (hR m))).map (F m n)).toFiniteMeasure)
            atTop (𝓝 (νR m))) ∧
          (∀ m r (hr : 0 < r) (hrR : r < R m), Tendsto (fun n =>
            (riemannianVolumeMeasure I (M (φ n)) (g (φ n))
              (riemannianBallOf (g (φ n)) (o (φ n)) r) /
              riemannianVolumeMeasure I (M (φ n)) (g (φ n))
                (riemannianBallOf (g (φ n)) (o (φ n)) 1)).toNNReal •
              ((riemannianBallProbability (g (φ n)) (hg (φ n)) (o (φ n)) r hr).map
                (F m n ∘ Set.inclusion (show
                  riemannianClosedBallOf (g (φ n)) (o (φ n)) r ⊆
                    riemannianClosedBallOf (g (φ n)) (o (φ n)) (R m) from
                    fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal hrR.le)))).toFiniteMeasure)
            atTop (𝓝 ((νR m).restrict (ball b r)))) ∧
          (∀ z : Y, ∀ r : ℝ, 0 < r → ν (sphere z r) = 0) ∧
          Continuous u ∧
          (∀ m, LipschitzOnWith (L (m + 1)) u (Metric.closedBall b (R m))) ∧
          (∀ m y, y ∈ Metric.closedBall b (R m) → |u y| ≤ C (m + 1)) ∧
          (∀ m η, 0 < η → ∀ᶠ n in atTop,
            ∀ x : riemannianClosedBallOf (g (φ n)) (o (φ n)) (R m),
              |f (φ n) x - u (F m n x)| < η) ∧
          (∀ m, ∃ (hm : MemLp u 2 (νR m : Measure Y))
            (he : cheegerEnergy (νR m : Measure Y) (hm.toLp u) ≠ (⊤ : ℝ≥0∞)),
            cheegerEnergy (νR m : Measure Y) (hm.toLp u) ≤
              (2 : ℝ≥0∞)⁻¹ * (L (m + 1) : ℝ≥0∞) ^ 2 * (νR m : Measure Y) univ ∧
            ∀ᵐ y ∂(νR m : Measure Y),
              minimalRelaxedSlope (hm.toLp u) he y ≤ L (m + 1)) ∧
          ∀ m,
          let σ (n : ℕ) : FiniteMeasure
              (riemannianClosedBallOf (g (φ n)) (o (φ n)) (R m)) :=
            (riemannianVolumeMeasure I (M (φ n)) (g (φ n))
              (riemannianBallOf (g (φ n)) (o (φ n)) (R m)) /
              riemannianVolumeMeasure I (M (φ n)) (g (φ n))
                (riemannianBallOf (g (φ n)) (o (φ n)) 1)).toNNReal •
              (riemannianBallProbability (g (φ n)) (hg (φ n)) (o (φ n)) (R m)
                (zero_lt_one.trans (hR m))).toFiniteMeasure
          (∀ n, Integrable (fun x : riemannianClosedBallOf (g (φ n)) (o (φ n)) (R m) =>
            (f (φ n) x - u (F m n x)) ^ 2) (σ n : Measure _)) ∧
          Tendsto (fun n => ∫ x : riemannianClosedBallOf (g (φ n)) (o (φ n)) (R m),
            (f (φ n) x - u (F m n x)) ^ 2 ∂(σ n : Measure _))
            atTop (𝓝 0) ∧
          (∀ n, Integrable (fun x : riemannianClosedBallOf (g (φ n)) (o (φ n)) (R m) =>
            f (φ n) x ^ 2) (σ n : Measure _)) ∧
          Tendsto (fun n => ∫ x : riemannianClosedBallOf (g (φ n)) (o (φ n)) (R m),
            f (φ n) x ^ 2 ∂(σ n : Measure _)) atTop
            (𝓝 (∫ y, u y ^ 2 ∂(νR m : Measure Y))) ∧
          Tendsto (fun n => (σ n).map (fun x : riemannianClosedBallOf (g (φ n)) (o (φ n)) (R m) =>
            (F m n x, f (φ n) x))) atTop
            (𝓝 ((νR m).map (fun y => (y, u y)))) ∧
          ∀ ψ : Y →ᵇ ℝ, Tendsto
            (fun n => ∫ x : riemannianClosedBallOf (g (φ n)) (o (φ n)) (R m),
              f (φ n) x * ψ (F m n x) ∂(σ n : Measure _)) atTop
            (𝓝 (∫ y, u y * ψ y ∂(νR m : Measure Y))) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  obtain ⟨ι, hι, Y, mY, pY, hex⟩ := exists_normalized_riemannian_exhaustion_with_scalar_convergence
    M g hg o hq R hR hmono hRtop hRic ρ hρ f L C hf hgrad hbound
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨z, ν, νR, F, δ, ε, u, hloc, hs, hunit, hνR, hFm, hbase, hδ, hδlim,
    hFb, hdist, hdense, hεlim, hclose, hweak, hsmall, hsphere, hu, huL, huC, hconv, hstrong⟩ := hex
  refine ⟨ι, hι, Y, mY, pY, z, ν, νR, F, δ, ε, u, hloc, hs, hunit, hνR, hFm, hbase,
    hδ, hδlim, hFb, hdist, hdense, hεlim, hclose, hweak, hsmall, hsphere,
    hu, huL, huC, hconv, ?_, hstrong⟩
  intro m
  have hcarry : ∀ᵐ y ∂(νR m : Measure Y), y ∈ Metric.closedBall z (R m) := by
    rw [hνR m]
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
    exact Metric.ball_subset_closedBall hy
  exact finite_energy_of_lipschitz_on_observation (νR m) (Metric.closedBall z (R m))
    ⟨z, Metric.mem_closedBall_self (zero_lt_one.trans (hR m)).le⟩ hcarry
    u (L (m + 1)) (C (m + 1)) (huL m) (huC m)

end RicciFlow.Analysis.Estimates
