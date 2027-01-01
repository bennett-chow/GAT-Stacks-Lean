/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.RicciLimitScalarEnergy
import RicciFlow.Analysis.Estimates.ScalarVarianceEnergy

/-! The actual Ricci-limit scalar compactness witness satisfies a local variance
lower bound for the original normalized source gradient energies. This is a
Poincare consequence of strong scalar convergence; full varying-energy lower
semicontinuity remains a separate theorem. -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology NNReal ENNReal ProbabilityTheory BoundedContinuousFunction
namespace RicciFlow.Analysis.Estimates
open Bundle Manifold Metric
open scoped Manifold ContDiff ENNReal ProbabilityTheory BoundedContinuousFunction
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Integral.Measure
open Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- The actual scalar compactness witness has a variance lower bound for the
original source gradient energies on every selected observation. Canonical
energy, the original maps and all strong scalar convergence outputs are retained. -/
theorem exists_normalized_riemannian_exhaustion_with_scalar_variance_energy
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) {q : ℝ} (hq : 0 ≤ q)
    (R : ℕ → ℝ) (hR : ∀ m, 1 < R m) (hmono : StrictMono R)
    (hRtop : Tendsto R atTop atTop)
    (hRic : ∀ i, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (ρ : ℕ → ℝ) (hρ : ∀ m, 3 * R m < ρ m)
    (f : ∀ i, M i → ℝ) (L C : ℕ → ℝ≥0)
    (hf : ∀ m i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) (riemannianBallOf (g i) (o i) (ρ m)))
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
          (∀ m,
          let σ (n : ℕ) : FiniteMeasure
              (riemannianClosedBallOf (g (φ n)) (o (φ n)) (R m)) :=
            (riemannianVolumeMeasure I (M (φ n)) (g (φ n))
              (riemannianBallOf (g (φ n)) (o (φ n)) (R m)) /
              riemannianVolumeMeasure I (M (φ n)) (g (φ n))
                (riemannianBallOf (g (φ n)) (o (φ n)) 1)).toNNReal •
              (riemannianBallProbability (g (φ n)) (hg (φ n)) (o (φ n)) (R m)
                (zero_lt_one.trans (hR m))).toFiniteMeasure
          ENNReal.ofReal
            ((∫ y in Metric.ball b (R m / 3),
              (u y - (∫ x in Metric.ball b (R m / 3), u x ∂(νR m : Measure Y)) /
                (νR m (Metric.ball b (R m / 3)) : ℝ)) ^ 2 ∂(νR m : Measure Y)) /
              (8 * (R m / 3) ^ 2 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
                Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * (R m / 3)))))) ≤
            Filter.liminf (fun n => ENNReal.ofReal
              (∫ x : riemannianClosedBallOf (g (φ n)) (o (φ n)) (R m),
                normGradSqFun (g (φ n)) (f (φ n)) x ∂(σ n : Measure _))) atTop) ∧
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
  obtain ⟨ι, hι, Y, mY, pY, hex⟩ := exists_normalized_riemannian_exhaustion_with_scalar_energy
    M g hg o hq R hR hmono hRtop hRic ρ hρ f L C
    (fun m i => (hf m i).of_le (by simp)) hgrad hbound
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨z, ν, νR, F, δ, ε, u, hloc, hs, hunit, hνR, hFm, hbase, hδ, hδlim,
    hFb, hdist, hdense, hεlim, hclose, hweak, hsmall, hsphere, hu, huL, huC, hconv,
    henergy, hstrong⟩ := hex
  refine ⟨ι, hι, Y, mY, pY, z, ν, νR, F, δ, ε, u, hloc, hs, hunit, hνR, hFm, hbase,
    hδ, hδlim, hFb, hdist, hdense, hεlim, hclose, hweak, hsmall, hsphere,
    hu, huL, huC, hconv, henergy, ?_, hstrong⟩
  intro m
  let σ (n : ℕ) : FiniteMeasure
      (riemannianClosedBallOf (g (ι n)) (o (ι n)) (R m)) :=
    (riemannianVolumeMeasure I (M (ι n)) (g (ι n))
      (riemannianBallOf (g (ι n)) (o (ι n)) (R m)) /
      riemannianVolumeMeasure I (M (ι n)) (g (ι n))
        (riemannianBallOf (g (ι n)) (o (ι n)) 1)).toNNReal •
      (riemannianBallProbability (g (ι n)) (hg (ι n)) (o (ι n)) (R m)
        (zero_lt_one.trans (hR m))).toFiniteMeasure
  have hw : Tendsto (fun n => (σ n).map (F m n)) atTop (𝓝 (νR m)) := by
    convert hweak m using 1
    funext n
    rw [show σ n = _ from rfl, FiniteMeasure.map_smul _ (hFm m n).aemeasurable]
    rfl
  have hr : 0 < R m / 3 := by linarith [hR m]
  have hrR : R m / 3 < R m := by linarith [hR m]
  have hpos : νR m (Metric.ball z (R m / 3)) ≠ 0 := by
    have hBall : (νR m (Metric.ball z (R m / 3)) : ℝ≥0∞) =
        ν (Metric.ball z (R m / 3)) := by
      rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hνR m,
        Measure.restrict_apply Metric.isOpen_ball.measurableSet,
        inter_eq_left.mpr (Metric.ball_subset_ball hrR.le)]
    have hνpos := (Measure.mem_support_iff_forall z).mp
      (show z ∈ ν.support by rw [hs]; trivial)
      (Metric.ball z (R m / 3)) (Metric.ball_mem_nhds z hr)
    intro hh
    rw [hh, ENNReal.coe_zero] at hBall
    exact hνpos.ne' hBall.symm
  have hsμ : (νR m : Measure Y) (Metric.sphere z (R m / 3)) = 0 := by
    rw [hνR m]
    exact Measure.absolutelyContinuous_restrict (hsphere z (R m / 3) hr)
  obtain ⟨hm, _, _, _⟩ := henergy m
  obtain ⟨_, _, _, hnorm, _, hpair⟩ := hstrong m
  have hdlim : Tendsto (fun n => 2 * δ m n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hδlim m).const_mul 2
  have hP := scalar_variance_div_poincare_le_liminf_source_energy
    (fun n => M (ι n)) (fun n => g (ι n)) (fun n => hg (ι n)) hn hq
    (fun n => hRic (ι n)) (fun n => o (ι n)) z hr
    (show 3 * (R m / 3) < ρ m by linarith [hR m, hρ m])
    (fun n => 2 * δ m n) hdlim
  have h3 : 3 * (R m / 3) = R m := by ring
  dsimp only at hP
  rw! [h3] at hP
  exact hP (F m) (hbase m) (hdist m) (fun n => f (ι n)) (fun n => hf m (ι n))
    (hFm m) (νR m) hw hsμ hpos u hu.measurable hm hpair hnorm

end RicciFlow.Analysis.Estimates
