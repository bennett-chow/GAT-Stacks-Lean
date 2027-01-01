/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.SmoothTestRecovery
import RicciFlow.MeasureTheory.Integral.ScalarUniformApproximation

/-! Smooth compact recovery through measured distance approximations.
The source functions retain uniform scalar approximation, strong scalar L2
convergence and bounded-continuous weak testing through the same maps. Actual
gradient energies are bounded, with the support-buffer cost retained. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal BoundedContinuousFunction
namespace RicciFlow.Analysis.Estimates
open DifferentialGeometry Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Compact smooth recovery through the actual measurable distance maps also
recovers scalar integrals and squared norms. Its actual gradient energies are
integrable and bounded by the common pointwise bound times the observation mass.
No optimal limiting Dirichlet-energy identity is asserted. -/
theorem exists_measured_smooth_test_family_of_tendsto_distance_error
    (N : ℕ → Type*) [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace H (N i)]
    [∀ i, IsManifold I ∞ (N i)] [∀ i, T2Space (N i)]
    [∀ i, T2Space (TangentBundle I (N i))] [∀ i, SigmaCompactSpace (N i)]
    [∀ i, ConnectedSpace (N i)]
    (g : ∀ i, SmoothRiemannianMetric I (N i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (o : ∀ i, N i) (z : Y)
    {r a b R : ℝ} (hb : 0 < b) (hR : 0 < R) (hab : a < b) (hbR : b < R)
    (δ : ℕ → ℝ) (hδ : ∀ i, 0 ≤ δ i) (hδlim : Tendsto δ atTop (𝓝 0)) (hra : r < a)
    (F : ∀ i, riemannianClosedBallOf (g i) (o i) R → Y)
    (hbase : ∀ i, F i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩ = z)
    (hF : ∀ i (x y : riemannianClosedBallOf (g i) (o i) R),
      |dist (F i x) (F i y) - (riemannianEDistOf (g i) (x : N i) y).toReal| ≤ δ i)
    {φ : Y → ℝ} {L C : ℝ≥0} (hφ : LipschitzWith L φ) (hC : ∀ y, |φ y| ≤ C)
    (hsupp : tsupport φ ⊆ Metric.closedBall z r) :
    let : ∀ i, MeasurableSpace (N i) := fun i => borel (N i)
    let : ∀ i, BorelSpace (N i) := fun _ => ⟨rfl⟩
    ∀ (σ : ∀ i, FiniteMeasure (riemannianClosedBallOf (g i) (o i) R))
      (hFm : ∀ i, Measurable (F i)) (ν : FiniteMeasure Y),
    Tendsto (fun i => (σ i).map (F i)) atTop (𝓝 ν) →
    ∃ u : ∀ i, N i → ℝ,
      (∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u i)) ∧ (∀ i, HasCompactSupport (u i)) ∧
      (∀ i, tsupport (u i) ⊆ riemannianBallOf (g i) (o i) R) ∧
      (∀ i x, |u i x| ≤ C + 1) ∧
      (∀ i x, normGradSqFun (g i) (u i) x ≤ ((C : ℝ) / (b - a) + L + 1) ^ 2) ∧
      (∀ i, Integrable (fun x : riemannianClosedBallOf (g i) (o i) R => u i x ^ 2)
        (σ i : Measure (riemannianClosedBallOf (g i) (o i) R))) ∧
      Tendsto (fun i => ∫ x, u i x ^ 2
        ∂(σ i : Measure (riemannianClosedBallOf (g i) (o i) R))) atTop
          (𝓝 (∫ y, φ y ^ 2 ∂(ν : Measure Y))) ∧
      (∀ i, Integrable (fun x : riemannianClosedBallOf (g i) (o i) R =>
          (u i x - φ (F i x)) ^ 2)
        (σ i : Measure (riemannianClosedBallOf (g i) (o i) R))) ∧
      Tendsto (fun i => ∫ x, (u i x - φ (F i x)) ^ 2
        ∂(σ i : Measure (riemannianClosedBallOf (g i) (o i) R))) atTop (𝓝 0) ∧
      Tendsto (fun i => ∫ x, u i x
        ∂(σ i : Measure (riemannianClosedBallOf (g i) (o i) R))) atTop
          (𝓝 (∫ y, φ y ∂(ν : Measure Y))) ∧
      (∀ i, Integrable (fun x : riemannianClosedBallOf (g i) (o i) R =>
          normGradSqFun (g i) (u i) x)
        (σ i : Measure (riemannianClosedBallOf (g i) (o i) R))) ∧
      (∀ i, (∫ x, normGradSqFun (g i) (u i) x
        ∂(σ i : Measure (riemannianClosedBallOf (g i) (o i) R))) ≤
          ((C : ℝ) / (b - a) + L + 1) ^ 2 * (σ i).mass) ∧
      (∀ ψ : Y →ᵇ ℝ,
        (∀ i, Integrable (fun x : riemannianClosedBallOf (g i) (o i) R => u i x * ψ (F i x))
          (σ i : Measure (riemannianClosedBallOf (g i) (o i) R))) ∧
        Tendsto (fun i => ∫ x, u i x * ψ (F i x)
        ∂(σ i : Measure (riemannianClosedBallOf (g i) (o i) R))) atTop
          (𝓝 (∫ y, φ y * ψ y ∂(ν : Measure Y)))) ∧
      (∀ τ > 0, ∀ᶠ i in atTop, ∀ x : riemannianClosedBallOf (g i) (o i) R,
        |u i x - φ (F i x)| < τ) := by
  let : ∀ i, MeasurableSpace (N i) := fun i => borel (N i)
  let : ∀ i, BorelSpace (N i) := fun _ => ⟨rfl⟩
  dsimp only
  intro σ hFm ν hν
  obtain ⟨u, hu, huc, husupp, hubound, hugrad, huerr⟩ :=
    exists_smooth_test_family_of_tendsto_distance_error N g hg o z hb hR hab hbR δ hδ hδlim
      hra F hbase hF hφ hC hsupp
  let X (i : ℕ) := riemannianClosedBallOf (g i) (o i) R
  let : ∀ i, Nonempty (X i) := fun i => ⟨⟨o i, by
    change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
    rw [riemannianEDistOf_self]; exact bot_le⟩⟩
  let ψ : Y →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup φ hφ.continuous C
    (fun y => by simpa only [Real.norm_eq_abs] using hC y)
  let e := fun i => ⨆ x : X i, |u i x - φ (F i x)|
  have hebdd (i : ℕ) : BddAbove (range fun x : X i => |u i x - φ (F i x)|) := by
    refine ⟨2 * (C : ℝ) + 1, ?_⟩
    rintro v ⟨x, rfl⟩
    have ht := abs_sub_le (u i x) 0 (φ (F i x))
    simp only [sub_zero, zero_sub, abs_neg] at ht
    linarith only [ht, hubound i x, hC (F i x)]
  have he (i : ℕ) (x : X i) : |u i x - φ (F i x)| ≤ e i := le_ciSup (hebdd i) x
  have he0 (i : ℕ) : 0 ≤ e i := by
    obtain ⟨x⟩ := (inferInstance : Nonempty (X i))
    exact (abs_nonneg _).trans (he i x)
  have helim : Tendsto e atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro τ hτ
    filter_upwards [huerr (τ / 2) (half_pos hτ)] with i hi
    have hi' : e i ≤ τ / 2 := ciSup_le (fun x => (hi x).le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (he0 i)]
    linarith only [hi', hτ]
  have hum (i : ℕ) : AEStronglyMeasurable (fun x : X i => u i x) (σ i : Measure (X i)) :=
    ((hu i).continuous.comp continuous_subtype_val).aestronglyMeasurable
  have hsq := FiniteMeasure.tendsto_integral_square_of_tendsto_map_of_uniform_error
    σ F hFm hν ψ (fun i x => u i x) hum helim
    (fun i => Eventually.of_forall (he i))
  have herr := FiniteMeasure.tendsto_integral_sq_error_of_tendsto_map_of_uniform_error
    σ F hFm hν ψ (fun i x => u i x) hum helim
    (fun i => Eventually.of_forall (he i))
  have hmean := FiniteMeasure.tendsto_integral_of_tendsto_map_of_uniform_error
    σ F hFm hν ψ (fun i x => u i x) hum helim
    (fun i => Eventually.of_forall (he i))
  let K := ((C : ℝ) / (b - a) + L + 1) ^ 2
  have hgi (i : ℕ) : Integrable (fun x : X i => normGradSqFun (g i) (u i) x)
      (σ i : Measure (X i)) := by
    apply (integrable_const K).mono'
      (((normGradSqFun_contMDiff (g i) (hu i)).continuous.comp
        continuous_subtype_val).aestronglyMeasurable)
    exact Eventually.of_forall (fun x => by
      simpa only [Function.comp_def, Real.norm_eq_abs,
        abs_of_nonneg (normGradSqFun_nonneg (g i) (u i) x)]
        using hugrad i x)
  refine ⟨u, hu, huc, husupp, hubound, hugrad, hsq.1, hsq.2, herr.1, herr.2, hmean.2,
    hgi, ?_, ?_, huerr⟩
  · intro i
    have hb := integral_mono (hgi i) (integrable_const K) (fun x => hugrad i x)
    simpa only [integral_const, smul_eq_mul, Measure.real, ← FiniteMeasure.ennreal_mass,
      ENNReal.coe_toReal, mul_comm] using hb
  · intro χ
    exact FiniteMeasure.tendsto_integral_mul_test_of_tendsto_map_of_uniform_error
      σ F hFm hν ψ χ (fun i x => u i x) hum helim
      (fun i => Eventually.of_forall (he i))

end RicciFlow.Analysis.Estimates
