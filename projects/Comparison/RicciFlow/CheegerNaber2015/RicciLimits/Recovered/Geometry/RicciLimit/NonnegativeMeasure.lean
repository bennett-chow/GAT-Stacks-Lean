/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.RicciLimit.PrescribedLimit
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.Comparison.AsymptoticRicciLimit

/-! Actual sources with one global Ricci lower bound and asymptotically nonnegative Ricci
curvature give a normalized measure on the prescribed proper pointed limit with sharp
Euclidean comparison at every center. All source maps, radii and normalizations survive.
No measure uniqueness, Hausdorff identification or metric-cone structure is asserted. -/

noncomputable section
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry BonnetMyers _root_.Metric
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal ProbabilityTheory NNReal _root_.Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem exists_normalized_riemannian_exhaustion_on_limit_of_asymptotic_nonnegative_ricci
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
    (hRicSmall : ∀ q' : ℝ, 0 < q' → ∀ᶠ i in atTop, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q' ^ 2))))
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] (p : Y)
    (hlim :
      let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace I (M i)
      let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
      Metric.TendstoPointedGromovHausdorff M o p) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    let : MeasurableSpace Y := borel Y
    let : BorelSpace Y := ⟨rfl⟩
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ (ν : Measure Y) (νR : ℕ → FiniteMeasure Y)
          (F : ∀ m n, riemannianClosedBallOf (g (φ n)) (o (φ n)) (R m) → Y)
          (δ ε : ℕ → ℕ → ℝ),
          IsLocallyFiniteMeasure ν ∧ ν.support = univ ∧ ν (ball p 1) = 1 ∧
          (∀ m, (νR m : Measure Y) = ν.restrict (ball p (R m))) ∧
          (∀ m n, Measurable (F m n)) ∧
          (∀ m n, F m n ⟨o (φ n), by
            change riemannianEDistOf (g (φ n)) (o (φ n)) (o (φ n)) ≤ ENNReal.ofReal (R m)
            rw [riemannianEDistOf_self]; exact bot_le⟩ = p) ∧
          (∀ m n, 0 < δ m n) ∧ (∀ m, Tendsto (δ m) atTop (𝓝 0)) ∧
          (∀ m n x, F m n x ∈ closedBall p (R m)) ∧
          (∀ m n x y, |dist (F m n x) (F m n y) -
            (riemannianEDistOf (g (φ n)) (x : M (φ n)) (y : M (φ n))).toReal| ≤
              2 * δ m n) ∧
          (∀ m n z, z ∈ ball p (R m) → ∃ x, dist (F m n x) z ≤ 2 * δ m n) ∧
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
            atTop (𝓝 ((νR m).restrict (ball p r)))) ∧
          (∀ z : Y, ∀ r : ℝ, 0 < r → ν (sphere z r) = 0) ∧
          (∀ m r (hr : 0 < r) (hrR : r < R m),
            let : Nonempty Y := ⟨p⟩
            let P : ℕ → ProbabilityMeasure Y := fun n =>
              (riemannianBallProbability (g (φ n)) (hg (φ n)) (o (φ n)) r hr).map
                (F m n ∘ Set.inclusion (show
                  riemannianClosedBallOf (g (φ n)) (o (φ n)) r ⊆
                    riemannianClosedBallOf (g (φ n)) (o (φ n)) (R m) from
                    fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal hrR.le)))
            let w : ℕ → ℝ≥0 := fun n =>
              (riemannianVolumeMeasure I (M (φ n)) (g (φ n))
                (riemannianBallOf (g (φ n)) (o (φ n)) r) /
                riemannianVolumeMeasure I (M (φ n)) (g (φ n))
                  (riemannianBallOf (g (φ n)) (o (φ n)) 1)).toNNReal
            Tendsto w atTop (𝓝 (((νR m).restrict (ball p r)).mass)) ∧
              Tendsto P atTop (𝓝 (((νR m).restrict (ball p r)).normalize))) ∧
          (∀ z : Y, ∀ r s : ℝ, 0 < r → r ≤ s →
            ν (closedBall z s) ≤
              ENNReal.ofReal ((s / r) ^ Module.finrank ℝ E) * ν (closedBall z r)) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨φ, hφ, ν, νR, F, δ, ε, hloc, hs, hu, hr, hFm, hFo, hδp, hδlim,
    hFb, hdist, hdense, hεlim, hε, hweak, hsmall, hsphere, hnorm, hcomp⟩ :=
    exists_normalized_riemannian_exhaustion_on_limit_with_comparison_family
      M g hg o hq R hR hmono hRtop hRic (Ioi 0) (fun _ hq' => hq'.le) hRicSmall p hlim
  refine ⟨φ, hφ, ν, νR, F, δ, ε, hloc, hs, hu, hr, hFm, hFo, hδp, hδlim,
    hFb, hdist, hdense, hεlim, hε, hweak, hsmall, hsphere, hnorm, ?_⟩
  intro z r s hrpos hrs
  have hh := closedBall_euclidean_ratio_of_hyperbolic_comparison ν
    (Module.finrank ℝ E - 1) z hrpos hrs (fun q' hq' => hcomp q' hq' z r s hrpos hrs)
  simpa only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Module.finrank ℝ E)))]
    using hh
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
