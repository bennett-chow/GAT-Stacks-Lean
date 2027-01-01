/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.RiemannianPoissonDirichlet
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.RicciLimit.PointedCompactness

/-! Finite-energy Dirichlet testing on the constructed Ricci-limit exhaustion.
All selected observations share the original subsequence and unit-volume
normalization. The estimates control forcing and do not identify a limit gradient. -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology NNReal ENNReal ProbabilityTheory BoundedContinuousFunction
namespace RicciFlow.Analysis.Elliptic
open scoped NNReal ENNReal ProbabilityTheory BoundedContinuousFunction
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Riemannian Integral.Measure
open Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- One actual normalized Ricci-limit exhaustion carries canonical finite-energy
Dirichlet test estimates for source Poisson solutions. The same subsequence,
approximation maps and common unit-volume normalization remain explicit. -/
theorem exists_riemannian_exhaustion_with_poisson_dirichlet_tests
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {q : ℝ} (hq : 0 ≤ q) (R : ℕ → ℝ)
    (hR : ∀ m, 1 < R m) (hmono : StrictMono R)
    (hRtop : Tendsto R atTop atTop)
    (hRic : ∀ i, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    ∃ ι : ℕ → ℕ, StrictMono ι ∧
      ∃ (Y : Type) (_ : MetricSpace Y) (_ : ProperSpace Y),
        let : MeasurableSpace Y := borel Y
        let : BorelSpace Y := ⟨rfl⟩
        ∃ (z : Y) (ν : Measure Y) (νR : ℕ → FiniteMeasure Y)
          (F : ∀ m i, riemannianClosedBallOf (g (ι i)) (o (ι i)) (R m) → Y)
          (δ : ℕ → ℕ → ℝ),
          IsLocallyFiniteMeasure ν ∧ ν.support = univ ∧ ν (Metric.ball z 1) = 1 ∧
          (∀ m, (νR m : Measure Y) = ν.restrict (Metric.ball z (R m))) ∧
          (∀ m i, Measurable (F m i)) ∧
          (∀ m i, F m i ⟨o (ι i), by
            change riemannianEDistOf (g (ι i)) (o (ι i)) (o (ι i)) ≤ ENNReal.ofReal (R m)
            rw [riemannianEDistOf_self]; exact bot_le⟩ = z) ∧
          (∀ m i, 0 < δ m i) ∧ (∀ m, Tendsto (δ m) atTop (𝓝 0)) ∧
          (∀ m i x, F m i x ∈ Metric.closedBall z (R m)) ∧
          (∀ m i x y, |dist (F m i x) (F m i y) -
            (riemannianEDistOf (g (ι i)) (x : M (ι i)) (y : M (ι i))).toReal| ≤
              2 * δ m i) ∧
          (∀ m i y, y ∈ Metric.ball z (R m) → ∃ x, dist (F m i x) y ≤ 2 * δ m i) ∧
          (∀ m, Tendsto (fun i =>
            (riemannianVolumeMeasure I (M (ι i)) (g (ι i))
              (riemannianBallOf (g (ι i)) (o (ι i)) (R m)) /
              riemannianVolumeMeasure I (M (ι i)) (g (ι i))
                (riemannianBallOf (g (ι i)) (o (ι i)) 1)).toNNReal •
              ((riemannianBallProbability (g (ι i)) (hg (ι i)) (o (ι i)) (R m)
                (zero_lt_one.trans (hR m))).map (F m i)).toFiniteMeasure)
            atTop (𝓝 (νR m))) ∧
          ∀ (m : ℕ) (r : ℝ), r < R m →
          ∀ (u : ∀ i, M (ι i) → ℝ),
          (∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i)
            (riemannianBallOf (g (ι i)) (o (ι i)) (R m))) →
          ∀ (c : ℕ → ℝ) (cLim : ℝ), Tendsto c atTop (𝓝 cLim) →
          (∀ i x, x ∈ riemannianBallOf (g (ι i)) (o (ι i)) (R m) →
            laplacian (LeviCivita (g (ι i))) (g (ι i)) (u i) x = c i) →
          let σ (i : ℕ) :=
            (riemannianVolumeMeasure I (M (ι i)) (g (ι i))
              (riemannianBallOf (g (ι i)) (o (ι i)) (R m)) /
              riemannianVolumeMeasure I (M (ι i)) (g (ι i))
                (riemannianBallOf (g (ι i)) (o (ι i)) 1)).toNNReal •
              (riemannianBallProbability (g (ι i)) (hg (ι i)) (o (ι i)) (R m)
                (zero_lt_one.trans (hR m))).toFiniteMeasure
          (∀ i, Integrable
            (fun x : riemannianClosedBallOf (g (ι i)) (o (ι i)) (R m) =>
              normGradSqFun (g (ι i)) (u i) x) (σ i : Measure _)) →
          ∀ v : Lp ℝ 2 (νR m : Measure Y),
          cheegerEnergy (νR m : Measure Y) v ≠ (⊤ : ℝ≥0∞) →
          (∀ᵐ y ∂(νR m : Measure Y), y ∉ Metric.closedBall z r → v y = 0) →
          (∀ C : ℝ, (∀ᶠ i in atTop,
            (∫ x : riemannianClosedBallOf (g (ι i)) (o (ι i)) (R m),
              normGradSqFun (g (ι i)) (u i) x ∂(σ i : Measure _)) ≤ C) →
            (cLim * ∫ y, v y ∂(νR m : Measure Y)) ^ 2 ≤
              2 * C * (cheegerEnergy (νR m : Measure Y) v).toReal) ∧
          (0 < (cheegerEnergy (νR m : Measure Y) v).toReal →
            ENNReal.ofReal ((cLim * ∫ y, v y ∂(νR m : Measure Y)) ^ 2 /
              (2 * (cheegerEnergy (νR m : Measure Y) v).toReal)) ≤
              Filter.liminf (fun i => ENNReal.ofReal
                (∫ x : riemannianClosedBallOf (g (ι i)) (o (ι i)) (R m),
                  normGradSqFun (g (ι i)) (u i) x ∂(σ i : Measure _))) atTop) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  obtain ⟨ι, hι, Y, mY, pY, hex⟩ :=
    exists_normalized_riemannian_exhaustion_with_comparison_family M g hg o hq R hR hmono
      hRtop hRic (∅ : Set ℝ) (by simp) (by simp)
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨z, ν, νR, F, δ, ε, hloc, hs, hu, hνR, hFm, hbase, hδ, hδlim,
    hFb, hdist, hdense, _, _, hweak, _, _, _⟩ := hex
  refine ⟨ι, hι, Y, mY, pY, z, ν, νR, F, δ, hloc, hs, hu, hνR, hFm, hbase,
    hδ, hδlim, hFb, hdist, hdense, hweak, ?_⟩
  intro m r hr u hu c cLim hc hΔ
  let w (i : ℕ) :=
    (riemannianVolumeMeasure I (M (ι i)) (g (ι i))
      (riemannianBallOf (g (ι i)) (o (ι i)) (R m)) /
      riemannianVolumeMeasure I (M (ι i)) (g (ι i))
        (riemannianBallOf (g (ι i)) (o (ι i)) 1)).toNNReal
  let σ (i : ℕ) := w i •
    (riemannianBallProbability (g (ι i)) (hg (ι i)) (o (ι i)) (R m)
      (zero_lt_one.trans (hR m))).toFiniteMeasure
  have hσ : Tendsto (fun i => (σ i).map (F m i)) atTop (𝓝 (νR m)) := by
    convert hweak m using 1
    funext i
    rw [show σ i = _ from rfl, FiniteMeasure.map_smul _ (hFm m i).aemeasurable]
    rfl
  have hdlim : Tendsto (fun i => 2 * δ m i) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hδlim m).const_mul 2
  exact riemannian_poisson_dirichlet_test_estimates
    (fun i => M (ι i)) (fun i => g (ι i)) (fun i => hg (ι i)) (fun i => o (ι i)) z
    (zero_lt_one.trans (hR m)) hr
    (fun i => 2 * δ m i) (fun i => mul_nonneg (by norm_num) (hδ m i).le)
    hdlim (F m) (hbase m) (hdist m) (hdense m) u hu c hc hΔ w (hFm m) (νR m) hσ

end RicciFlow.Analysis.Elliptic
