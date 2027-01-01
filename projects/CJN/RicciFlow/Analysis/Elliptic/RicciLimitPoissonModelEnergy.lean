/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.PoissonRadialEnergy
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.RicciLimit.PointedCompactness

/-! The actual Bishop--Gromov limit comparison and common unit-ball volume
normalization turn the radial test lower bound into an explicit model-volume
coefficient. No unknown limiting mass occurs in the final lower bound. -/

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

/-- One actual normalized Ricci-limit exhaustion carries a positive explicit
model-volume Poisson energy lower bound. The coefficient uses only the forcing,
radii, dimension and Ricci lower bound. Limit sphere-nullness and volume
comparison are supplied by the same exhaustion construction. -/
theorem exists_riemannian_exhaustion_with_model_poisson_energy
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
          (∀ y : Y, ∀ t : ℝ, 0 < t → ν (Metric.sphere y t) = 0) ∧
          (∀ y : Y, ∀ t s : ℝ, 0 < t → t ≤ s →
            ν (Metric.closedBall y s) ≤ ENNReal.ofReal
              (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) s /
                hyperbolicRadialVolume q (Module.finrank ℝ E - 1) t) *
                  ν (Metric.closedBall y t)) ∧
          ∀ (m : ℕ) (r : ℝ), 0 < r → r < R m →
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
          (ENNReal.ofReal (cLim ^ 2 /
            ((2 / r) ^ 2 * (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (R m) /
              hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (r / 2)) ^ 2)) ≤
            Filter.liminf (fun i => ENNReal.ofReal
              (∫ x : riemannianClosedBallOf (g (ι i)) (o (ι i)) (R m),
                normGradSqFun (g (ι i)) (u i) x ∂(σ i : Measure _))) atTop) ∧
          (cLim ≠ 0 → 0 < Filter.liminf (fun i => ENNReal.ofReal
              (∫ x : riemannianClosedBallOf (g (ι i)) (o (ι i)) (R m),
                normGradSqFun (g (ι i)) (u i) x ∂(σ i : Measure _))) atTop) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  obtain ⟨ι, hι, Y, mY, pY, hex⟩ :=
    exists_normalized_riemannian_exhaustion_with_comparison M g hg o hq R hR hmono
      hRtop hRic
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨z, ν, νR, F, δ, ε, hloc, hs, hunit, hνR, hFm, hbase, hδ, hδlim,
    hFb, hdist, hdense, _, _, hweak, _, hsphere, _, hcomparison⟩ := hex
  refine ⟨ι, hι, Y, mY, pY, z, ν, νR, F, δ, hloc, hs, hunit, hνR, hFm, hbase,
    hδ, hδlim, hFb, hdist, hdense, hweak, hsphere, hcomparison, ?_⟩
  intro m r hr hrR u hu c cLim hc hΔ
  dsimp only
  intro hEi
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
  have hνinner : (νR m (Metric.ball z (r / 2)) : ℝ≥0∞) =
      ν (Metric.ball z (r / 2)) := by
    rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hνR m,
      Measure.restrict_apply Metric.isOpen_ball.measurableSet,
      inter_eq_left.mpr (Metric.ball_subset_ball (by linarith : r / 2 ≤ R m))]
  have hp : 0 < ν (Metric.ball z (r / 2)) :=
    (Measure.mem_support_iff_forall z).mp (show z ∈ ν.support by rw [hs]; trivial)
      (Metric.ball z (r / 2)) (Metric.ball_mem_nhds z (by linarith))
  have hpNN : 0 < νR m (Metric.ball z (r / 2)) := by
    have hh : 0 < (νR m (Metric.ball z (r / 2)) : ℝ≥0∞) := hνinner.symm ▸ hp
    exact_mod_cast hh
  have hmass : 0 < (νR m).mass := hpNN.trans_le ((νR m).apply_le_mass _)
  have hh := poisson_forcing_sq_mul_ball_mass_le_liminf_energy
    (fun i => M (ι i)) (fun i => g (ι i)) (fun i => hg (ι i)) (fun i => o (ι i)) z
    hr hrR (fun i => 2 * δ m i) (fun i => mul_nonneg (by norm_num) (hδ m i).le)
    hdlim (F m) (hbase m) (hdist m) u hu c hc hΔ w (hFm m) (νR m) hσ hEi hmass
  let D := hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (R m) /
    hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (r / 2)
  have hD : 0 < D := div_pos (hyperbolicRadialVolume_pos hq (zero_lt_one.trans (hR m)))
    (hyperbolicRadialVolume_pos hq (by linarith))
  have hmassEq : ((νR m).mass : ℝ≥0∞) = ν (Metric.ball z (R m)) := by
    rw [FiniteMeasure.ennreal_mass, hνR m, Measure.restrict_apply MeasurableSet.univ,
      univ_inter]
  have hone : (1 : ℝ) ≤ (νR m).mass := by
    have he : (1 : ℝ≥0∞) ≤ ((νR m).mass : ℝ≥0∞) := by
      rw [hmassEq, ← hunit]
      exact measure_mono (Metric.ball_subset_ball (hR m).le)
    exact_mod_cast he
  have hball (t : ℝ) (ht : 0 < t) : ν (Metric.closedBall z t) = ν (Metric.ball z t) := by
    rw [← Metric.closedBall_sdiff_sphere, measure_sdiff_null (hsphere z t ht)]
  have hcomp := hcomparison z (r / 2) (R m) (by linarith) (by linarith)
  rw [hball _ (zero_lt_one.trans (hR m)), hball _ (by linarith)] at hcomp
  change ν (Metric.ball z (R m)) ≤ ENNReal.ofReal D * ν (Metric.ball z (r / 2)) at hcomp
  rw [← hmassEq, ← hνinner] at hcomp
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top) hcomp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD.le, ENNReal.coe_toReal,
    ENNReal.coe_toReal] at hreal
  have hsq : ((νR m).mass : ℝ) ^ 2 ≤
      D ^ 2 * (νR m (Metric.ball z (r / 2)) : ℝ) ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) hreal 2
  have ht : ((νR m).mass : ℝ) ≤ D ^ 2 * (νR m (Metric.ball z (r / 2)) : ℝ) ^ 2 := by
    nlinarith
  have hden : 0 < (2 / r) ^ 2 * D ^ 2 := by positivity
  have hden' : 0 < (2 / r) ^ 2 * ((νR m).mass : ℝ) := by positivity
  have hbound : ENNReal.ofReal (cLim ^ 2 / ((2 / r) ^ 2 * D ^ 2)) ≤
      Filter.liminf (fun i => ENNReal.ofReal
        (∫ x : riemannianClosedBallOf (g (ι i)) (o (ι i)) (R m),
          normGradSqFun (g (ι i)) (u i) x ∂(σ i : Measure _))) atTop := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hh
    apply (div_le_div_iff₀ hden hden').mpr
    calc
      cLim ^ 2 * ((2 / r) ^ 2 * ((νR m).mass : ℝ)) =
          ((2 / r) ^ 2 * cLim ^ 2) * ((νR m).mass : ℝ) := by ring
      _ ≤ ((2 / r) ^ 2 * cLim ^ 2) *
          (D ^ 2 * (νR m (Metric.ball z (r / 2)) : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ = (cLim * (νR m (Metric.ball z (r / 2)) : ℝ)) ^ 2 * ((2 / r) ^ 2 * D ^ 2) := by ring
  refine ⟨hbound, fun hcne => lt_of_lt_of_le (ENNReal.ofReal_pos.mpr ?_) hbound⟩
  exact div_pos (sq_pos_of_ne_zero hcne) hden

end RicciFlow.Analysis.Elliptic
