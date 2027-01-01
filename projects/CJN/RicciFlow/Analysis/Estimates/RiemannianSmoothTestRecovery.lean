/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.MeasuredSmoothTestRecovery
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.RicciLimit.PointedCompactness

/-! Smooth test recovery for the actual normalized Riemannian exhaustion.
All scalar convergence uses the approximation maps supplied by the imported
measured compactness theorem and the same unit-ball volume denominator. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal BoundedContinuousFunction ProbabilityTheory
namespace RicciFlow.Analysis.Estimates
open DifferentialGeometry Geometry.Operator Integral.Measure
open Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

section Integral
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual weighted ball observation uses the unit-ball volume denominator.
This identity holds for the Bochner integral without an integrability premise. -/
theorem integral_unit_weighted_riemannianBallProbability
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {R : ℝ} (hR : 0 < R) (f : M → ℝ) :
    let V := riemannianVolumeMeasure I M g
    (∫ x : riemannianClosedBallOf g o R, f x
      ∂(((V (riemannianBallOf g o R) / V (riemannianBallOf g o 1)).toNNReal •
        (riemannianBallProbability g hg o R hR).toFiniteMeasure :
          FiniteMeasure (riemannianClosedBallOf g o R)) : Measure _)) =
      (V (riemannianBallOf g o 1)).toReal⁻¹ * ∫ x in riemannianBallOf g o R, f x ∂V := by
  dsimp only
  rw [FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure]
  change ((riemannianVolumeMeasure I M g (riemannianBallOf g o R) /
    riemannianVolumeMeasure I M g (riemannianBallOf g o 1)).toNNReal : ℝ) *
    (∫ x : riemannianClosedBallOf g o R, f x
      ∂(riemannianBallProbability g hg o R hR : Measure _)) = _
  rw [integral_riemannianBallProbability g hg o R hR f]
  simp only [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
    ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_div, ENNReal.toReal_inv]
  have hRmass := riemannianBall_volume_ne_zero_ne_top g hg o hR
  have hRreal : (riemannianVolumeMeasure I M g (riemannianBallOf g o R)).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr hRmass
  field_simp
end Integral

/-- The actual normalized Riemannian exhaustion admits smooth compact scalar
recovery through its same subsequence and approximation maps. The gradient
bound includes the support-buffer cost; no Laplacian or optimal limiting energy
bound is asserted. -/
theorem exists_riemannian_exhaustion_with_smooth_test_recovery
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {q : ℝ} (hq : 0 ≤ q) (R : ℕ → ℝ) (hR : ∀ m, 1 < R m) (hmono : StrictMono R)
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
          ∀ (m : ℕ) (r a b : ℝ), 0 < b → a < b → b < R m → r < a →
          ∀ (f : Y → ℝ) (L C : ℝ≥0), LipschitzWith L f → (∀ y, |f y| ≤ C) →
            tsupport f ⊆ Metric.closedBall z r →
          let σ (i : ℕ) : FiniteMeasure (riemannianClosedBallOf (g (ι i)) (o (ι i)) (R m)) :=
            (riemannianVolumeMeasure I (M (ι i)) (g (ι i))
              (riemannianBallOf (g (ι i)) (o (ι i)) (R m)) /
              riemannianVolumeMeasure I (M (ι i)) (g (ι i))
                (riemannianBallOf (g (ι i)) (o (ι i)) 1)).toNNReal •
              (riemannianBallProbability (g (ι i)) (hg (ι i)) (o (ι i)) (R m)
                (zero_lt_one.trans (hR m))).toFiniteMeasure
    ∃ u : ∀ i, M (ι i) → ℝ,
      (∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u i)) ∧ (∀ i, HasCompactSupport (u i)) ∧
      (∀ i, tsupport (u i) ⊆ riemannianBallOf (g (ι i)) (o (ι i)) (R m)) ∧
      (∀ i x, |u i x| ≤ C + 1) ∧
      (∀ i x, normGradSqFun (g (ι i)) (u i) x ≤ ((C : ℝ) / (b - a) + L + 1) ^ 2) ∧
      (∀ i, Integrable (fun x : riemannianClosedBallOf (g (ι i)) (o (ι i)) (R m) => u i x ^ 2)
        (σ i : Measure (riemannianClosedBallOf (g (ι i)) (o (ι i)) (R m)))) ∧
      Tendsto (fun i => ∫ x, u i x ^ 2
        ∂(σ i : Measure (riemannianClosedBallOf (g (ι i)) (o (ι i)) (R m)))) atTop
          (𝓝 (∫ y, f y ^ 2 ∂(νR m : Measure Y))) ∧
      (∀ i, Integrable (fun x : riemannianClosedBallOf (g (ι i)) (o (ι i)) (R m) =>
          (u i x - f (F m i x)) ^ 2)
        (σ i : Measure (riemannianClosedBallOf (g (ι i)) (o (ι i)) (R m)))) ∧
      Tendsto (fun i => ∫ x, (u i x - f (F m i x)) ^ 2
        ∂(σ i : Measure (riemannianClosedBallOf (g (ι i)) (o (ι i)) (R m)))) atTop (𝓝 0) ∧
      Tendsto (fun i => ∫ x, u i x
        ∂(σ i : Measure (riemannianClosedBallOf (g (ι i)) (o (ι i)) (R m)))) atTop
          (𝓝 (∫ y, f y ∂(νR m : Measure Y))) ∧
      (∀ i, Integrable (fun x : riemannianClosedBallOf (g (ι i)) (o (ι i)) (R m) =>
          normGradSqFun (g (ι i)) (u i) x)
        (σ i : Measure (riemannianClosedBallOf (g (ι i)) (o (ι i)) (R m)))) ∧
      (∀ i, (∫ x, normGradSqFun (g (ι i)) (u i) x
        ∂(σ i : Measure (riemannianClosedBallOf (g (ι i)) (o (ι i)) (R m)))) ≤
          ((C : ℝ) / (b - a) + L + 1) ^ 2 * (σ i).mass) ∧
      (∀ ψ : Y →ᵇ ℝ,
        (∀ i, Integrable (fun x : riemannianClosedBallOf (g (ι i)) (o (ι i)) (R m) =>
          u i x * ψ (F m i x))
          (σ i : Measure (riemannianClosedBallOf (g (ι i)) (o (ι i)) (R m)))) ∧
        Tendsto (fun i => ∫ x, u i x * ψ (F m i x)
        ∂(σ i : Measure (riemannianClosedBallOf (g (ι i)) (o (ι i)) (R m)))) atTop
          (𝓝 (∫ y, f y * ψ y ∂(νR m : Measure Y)))) ∧
      (∀ τ > 0, ∀ᶠ i in atTop, ∀ x : riemannianClosedBallOf (g (ι i)) (o (ι i)) (R m),
        |u i x - f (F m i x)| < τ) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  obtain ⟨ι, hι, Y, mY, pY, hex⟩ :=
    exists_normalized_riemannian_exhaustion_with_comparison_family M g hg o hq R hR hmono
      hRtop hRic (∅ : Set ℝ) (by simp) (by simp)
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨z, ν, νR, F, δ, ε, hloc, hs, hu, hr, hFm, hbase, hδ, hδlim,
    hFb, hdist, hdense, _, _, hweak, _⟩ := hex
  refine ⟨ι, hι, Y, mY, pY, z, ν, νR, F, δ, hloc, hs, hu, hr, hFm, hbase,
    hδ, hδlim, hFb, hdist, hdense, hweak, ?_⟩
  intro m r a b hb hab hbR hra f L C hf hC hsupp
  let σ (i : ℕ) : FiniteMeasure (riemannianClosedBallOf (g (ι i)) (o (ι i)) (R m)) :=
    (riemannianVolumeMeasure I (M (ι i)) (g (ι i))
      (riemannianBallOf (g (ι i)) (o (ι i)) (R m)) /
      riemannianVolumeMeasure I (M (ι i)) (g (ι i))
        (riemannianBallOf (g (ι i)) (o (ι i)) 1)).toNNReal •
      (riemannianBallProbability (g (ι i)) (hg (ι i)) (o (ι i)) (R m)
        (zero_lt_one.trans (hR m))).toFiniteMeasure
  have hσ : Tendsto (fun i => (σ i).map (F m i)) atTop (𝓝 (νR m)) := by
    convert hweak m using 1
    funext i
    rw [show σ i = _ from rfl, FiniteMeasure.map_smul _ (hFm m i).aemeasurable]
    rfl
  have hdlim : Tendsto (fun i => 2 * δ m i) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hδlim m).const_mul 2
  exact exists_measured_smooth_test_family_of_tendsto_distance_error
    (fun i => M (ι i)) (fun i => g (ι i)) (fun i => hg (ι i)) (fun i => o (ι i)) z
    hb (zero_lt_one.trans (hR m)) hab hbR (fun i => 2 * δ m i)
    (fun i => mul_nonneg (by norm_num) (hδ m i).le) hdlim hra
    (F m) (hbase m) (hdist m) hf hC hsupp σ (hFm m) (νR m) hσ
end RicciFlow.Analysis.Estimates
