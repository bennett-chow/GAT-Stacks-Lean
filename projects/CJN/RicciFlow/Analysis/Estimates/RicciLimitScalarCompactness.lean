/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.RiemannianScalarExhaustion
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.RicciLimit.PointedCompactness

/-! Global scalar compactness instantiated on the actual normalized Ricci-limit
exhaustion. One composed subsequence retains all original maps, exact basepoints,
distortion, density, compatibility, unit-normalized measures, smaller-ball weak
limits and null spheres. Buffered gradient and scalar bounds construct a genuine
global continuous limit with local Lipschitz bounds. Energy liminf and singular
weak-gradient identification remain separate. -/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology NNReal BoundedContinuousFunction
namespace RicciFlow.Analysis.Estimates
open Bundle Manifold
open scoped Manifold ContDiff ENNReal ProbabilityTheory
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Integral.Measure
open Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Actual normalized Ricci-limit compactness and buffered gradient control
produce one global continuous scalar limit through the same measured maps. -/
theorem exists_normalized_riemannian_exhaustion_with_scalar_limit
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
          ∀ m η, 0 < η → ∀ᶠ n in atTop,
            ∀ x : riemannianClosedBallOf (g (φ n)) (o (φ n)) (R m),
              |f (φ n) x - u (F m n x)| < η := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  obtain ⟨ι, hι, Y, mY, pY, hex⟩ :=
    exists_normalized_riemannian_exhaustion
    M g hg o hq R hR hmono hRtop hRic
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨z, ν, νR, F, δ, ε, hloc, hs, hunit, hνR, hFm, hbase, hδ, hδlim,
    hFb, hdist, hdense, hεlim, hclose, hweak, hsmall, hsphere, _⟩ := hex
  have hdlim (m : ℕ) : Tendsto (fun n => 2 * δ m n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hδlim m).const_mul 2
  obtain ⟨κ, hκ, u, hu, huL, huC, hconv⟩ := exists_scalar_limit_on_riemannian_exhaustion
    (fun n => M (ι n)) (fun n => g (ι n)) (fun n => hg (ι n)) (fun n => o (ι n)) z
    R ρ (fun m => zero_lt_one.trans (hR m)) hmono hRtop hρ F hFb
    (fun m n => 2 * δ m n) ε (fun m n => mul_nonneg (by norm_num) (hδ m n).le)
    hdlim hεlim hdist hdense hclose (fun n => f (ι n)) L C
    (fun m n => hf m (ι n)) (fun m n => hgrad m (ι n)) (fun m n => hbound m (ι n))
  refine ⟨ι ∘ κ, hι.comp hκ, Y, mY, pY, z, ν, νR,
    (fun m n => F m (κ n)), (fun m n => δ m (κ n)), (fun m n => ε m (κ n)), u,
    hloc, hs, hunit, hνR, (fun m n => hFm m (κ n)), (fun m n => hbase m (κ n)),
    (fun m n => hδ m (κ n)), (fun m => (hδlim m).comp hκ.tendsto_atTop),
    (fun m n => hFb m (κ n)), (fun m n => hdist m (κ n)), (fun m n => hdense m (κ n)),
    (fun m => (hεlim m).comp hκ.tendsto_atTop), (fun m n => hclose m (κ n)),
    (fun m => (hweak m).comp hκ.tendsto_atTop),
    (fun m r hr hrR => (hsmall m r hr hrR).comp hκ.tendsto_atTop), hsphere,
    hu, huL, huC, hconv⟩

end RicciFlow.Analysis.Estimates
