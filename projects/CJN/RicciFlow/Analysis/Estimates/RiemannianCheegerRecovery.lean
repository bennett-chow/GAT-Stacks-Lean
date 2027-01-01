/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.MeasuredCheegerEnergyRecovery
import RicciFlow.Analysis.Estimates.RiemannianVolumeObservation
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper

/-! Finite-energy recovery for actual complete Riemannian members. The smaller
observation is the actual ball probability multiplied by its volume ratio to
the unit ball. The original distance approximation map lives on a larger ball;
its restriction and the same source indices determine all scalar graph laws.
Metric compatibility, properness and the reference-volume density are derived.
The energy conclusion is an upper bound; varying-space lower bounds remain open. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Metric
open scoped Manifold ContDiff Topology NNReal ENNReal BoundedContinuousFunction ProbabilityTheory
namespace RicciFlow.Analysis.Estimates
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Full finite-energy recovery on the actual unit-normalized smaller ball
observations, using the original maps on a larger complete Riemannian ball. -/
theorem exists_riemannian_smooth_cheegerEnergy_recovery
    (M : ℕ → Type*) [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
    [∀ n, IsManifold I ∞ (M n)] [∀ n, T2Space (M n)]
    [∀ n, T2Space (TangentBundle I (M n))] [∀ n, SigmaCompactSpace (M n)]
    [∀ n, ConnectedSpace (M n)]
    (g : ∀ n, SmoothRiemannianMetric I (M n)) (hg : ∀ n, RiemannianMetricComplete (g n))
    (o : ∀ n, M n) {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (z : Y)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (F : ∀ n, riemannianClosedBallOf (g n) (o n) R → Y)
    (hbase : ∀ n, F n ⟨o n, by
      change riemannianEDistOf (g n) (o n) (o n) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩ = z)
    (hdist : ∀ n (x y : riemannianClosedBallOf (g n) (o n) R),
      |dist (F n x) (F n y) - (riemannianEDistOf (g n) (x : M n) y).toReal| ≤ δ n)
    (hdense : ∀ n y, y ∈ Metric.ball z R → ∃ x, dist (F n x) y ≤ δ n) :
    let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
    let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
    let σ (n : ℕ) : FiniteMeasure (riemannianClosedBallOf (g n) (o n) r) :=
      (riemannianVolumeMeasure I (M n) (g n) (riemannianBallOf (g n) (o n) r) /
        riemannianVolumeMeasure I (M n) (g n) (riemannianBallOf (g n) (o n) 1)).toNNReal •
        (riemannianBallProbability (g n) (hg n) (o n) r hr).toFiniteMeasure
    let G (n : ℕ) := F n ∘ Set.inclusion (show
      riemannianClosedBallOf (g n) (o n) r ⊆ riemannianClosedBallOf (g n) (o n) R from
      fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal hrR.le))
    (∀ n, Measurable (F n)) → ∀ (ν : FiniteMeasure Y), ν ≠ 0 →
    Tendsto (fun n => (σ n).map (G n)) atTop (𝓝 ν) →
    (∀ᵐ y ∂(ν : Measure Y), y ∈ Metric.ball z r) →
    ∀ u : Lp ℝ 2 (ν : Measure Y), cheegerEnergy (ν : Measure Y) u ≠ (⊤ : ℝ≥0∞) →
    ∃ (v : Y → ℝ) (_ : Measurable v) (_ : (u : Y → ℝ) =ᵐ[(ν : Measure Y)] v)
      (w : ∀ n, M n → ℝ),
      (∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (w n)) ∧ (∀ n, HasCompactSupport (w n)) ∧
      (∀ n, tsupport (w n) ⊆ riemannianBallOf (g n) (o n) R) ∧
      (∀ n, Integrable (fun x : riemannianClosedBallOf (g n) (o n) r => w n x ^ 2)
        (σ n : Measure _)) ∧
      Tendsto (fun n => ∫ x : riemannianClosedBallOf (g n) (o n) r, w n x ^ 2
        ∂(σ n : Measure _)) atTop (𝓝 (‖u‖ ^ 2)) ∧
      (∀ n, Integrable (fun x : riemannianClosedBallOf (g n) (o n) r =>
        normGradSqFun (g n) (w n) x) (σ n : Measure _)) ∧
      (∀ ε > 0, ∀ᶠ n in atTop,
        (∫ x : riemannianClosedBallOf (g n) (o n) r, normGradSqFun (g n) (w n) x
          ∂(σ n : Measure _)) ≤ 2 * (cheegerEnergy (ν : Measure Y) u).toReal + ε) ∧
      Tendsto (fun n => (σ n).map (fun x => (G n x, w n x))) atTop
        (𝓝 (ν.map (fun y => (y, v y)))) := by
  let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
  let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
  dsimp only
  intro hFm ν hν hweak hcarry u hu
  let σ (n : ℕ) : FiniteMeasure (riemannianClosedBallOf (g n) (o n) r) :=
    (riemannianVolumeMeasure I (M n) (g n) (riemannianBallOf (g n) (o n) r) /
      riemannianVolumeMeasure I (M n) (g n) (riemannianBallOf (g n) (o n) 1)).toNNReal •
      (riemannianBallProbability (g n) (hg n) (o n) r hr).toFiniteMeasure
  let inc (n : ℕ) := Set.inclusion (show
    riemannianClosedBallOf (g n) (o n) r ⊆ riemannianClosedBallOf (g n) (o n) R from
    fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal hrR.le))
  let G (n : ℕ) := F n ∘ inc n
  let : ∀ n, TopologicalSpace.MetrizableSpace (M n) := fun n => Manifold.metrizableSpace I (M n)
  let : ∀ n, T3Space (M n) := fun n => inferInstance
  let : ∀ n, RiemannianBundle (fun x : M n => TangentSpace I x) :=
    fun n => ⟨(g n).toRiemannianMetric⟩
  let : ∀ n, IsContinuousRiemannianBundle E (fun x : M n => TangentSpace I x) :=
    fun n => ⟨⟨(g n).inner, (g n).contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : ∀ n, MetricSpace (M n) := fun n =>
    Geometry.Riemannian.HopfRinow.riemMetricSpace (I := I) (M := M n)
  have he (n : ℕ) (x y : M n) : edist x y = riemannianEDistOf (g n) x y :=
    IsRiemannianManifold.out (I := I) x y
  have hclosed (n : ℕ) (p : M n) (s : ℝ) (hs : 0 ≤ s) :
      riemannianClosedBallOf (g n) p s = Metric.closedBall p s := by
    ext x
    change riemannianEDistOf (g n) p x ≤ ENNReal.ofReal s ↔ dist x p ≤ s
    rw [← he, edist_dist, dist_comm p x, ENNReal.ofReal_le_ofReal_iff hs]
  have hR : 0 < R := hr.trans hrR
  have hball (n : ℕ) : riemannianBallOf (g n) (o n) R = Metric.ball (o n) R := by
    ext x
    change riemannianEDistOf (g n) (o n) x < ENNReal.ofReal R ↔ dist x (o n) < R
    rw [← he, edist_dist, dist_comm (o n) x, ENNReal.ofReal_lt_ofReal_iff hR]
  let : ∀ n, ProperSpace (M n) := fun n =>
    ProperSpace.of_isCompact_closedBall_of_le 0 (fun p s hs => by
      rw [← hclosed n p s hs]
      exact (hg n).closedEBall_isCompact p s)
  let F' (n : ℕ) : Metric.closedBall (o n) R → Y :=
    fun x => F n ⟨x, by simpa only [hclosed n (o n) R hR.le] using x.property⟩
  have hF'm (n : ℕ) : Measurable (F' n) :=
    (hFm n).comp (measurable_subtype_coe.subtype_mk)
  let j (n : ℕ) : riemannianClosedBallOf (g n) (o n) r → Metric.closedBall (o n) R :=
    fun x => ⟨x, by
      rw [← hclosed n (o n) R hR.le]
      exact x.property.trans (ENNReal.ofReal_le_ofReal hrR.le)⟩
  have hj (n : ℕ) : Measurable (j n) := measurable_subtype_coe.subtype_mk
  let τ (n : ℕ) := (σ n).map (j n)
  have hτmap (n : ℕ) : (τ n).map (F' n) = (σ n).map (G n) := by
    apply FiniteMeasure.toMeasure_injective
    simp only [τ, FiniteMeasure.toMeasure_map, Measure.map_map (hF'm n) (hj n)]
    rfl
  have hτlim : Tendsto (fun n => (τ n).map (F' n)) atTop (𝓝 ν) := by
    simpa only [hτmap] using hweak
  let c (n : ℕ) :=
    (riemannianVolumeMeasure I (M n) (g n) (riemannianBallOf (g n) (o n) 1)).toNNReal⁻¹
  have hτvol (n : ℕ) : (τ n : Measure (Metric.closedBall (o n) R)).map Subtype.val =
      c n • (riemannianVolumeMeasure I (M n) (g n)).restrict
        (riemannianBallOf (g n) (o n) r) := by
    change ((σ n : Measure (riemannianClosedBallOf (g n) (o n) r)).map (j n)).map
      Subtype.val = _
    rw [Measure.map_map measurable_subtype_coe (hj n)]
    exact map_unit_weighted_riemannianBallProbability_eq_smul_restrict (g n) (hg n) (o n) hr
  have hbase' (n : ℕ) : F' n ⟨o n, mem_closedBall_self hR.le⟩ = z := hbase n
  have hdist' (n : ℕ) (x y : Metric.closedBall (o n) R) :
      |dist (F' n x) (F' n y) - dist (x : M n) y| ≤ δ n := by
    have hh := hdist n
      ⟨x, by simpa only [hclosed n (o n) R hR.le] using x.property⟩
      ⟨y, by simpa only [hclosed n (o n) R hR.le] using y.property⟩
    simpa only [← he, edist_dist, ENNReal.toReal_ofReal dist_nonneg] using hh
  have hdense' (n : ℕ) (y : Y) (hy : y ∈ Metric.ball z R) :
      ∃ x, dist (F' n x) y ≤ δ n := by
    obtain ⟨x, hx⟩ := hdense n y hy
    exact ⟨⟨x, by simpa only [← hclosed n (o n) R hR.le] using x.property⟩, hx⟩
  obtain ⟨v, hvm, huv, w, hw, hwc, hws, hwi, hwlim, hEi, hElim, hgraph⟩ :=
    exists_measured_smooth_cheegerEnergy_recovery M g he o z hR
      (show r < (3 * r + R) / 4 by linarith)
      (show (3 * r + R) / 4 < (r + R) / 2 by linarith)
      (show (r + R) / 2 < (r + 3 * R) / 4 by linarith)
      (show (r + 3 * R) / 4 < R by linarith)
      δ hδ hδlim F' hbase' hdist' hdense' τ c
      (fun n => riemannianBallOf (g n) (o n) r) hτvol hF'm ν hν hτlim hcarry u hu
  have hInt (n : ℕ) (f : M n → ℝ) (hf : Measurable f) :
      (∫ x : Metric.closedBall (o n) R, f x ∂(τ n : Measure _)) =
        ∫ x : riemannianClosedBallOf (g n) (o n) r, f x ∂(σ n : Measure _) :=
    integral_map (hj n).aemeasurable (hf.comp measurable_subtype_coe).aestronglyMeasurable
  have hscalar (n : ℕ) := hInt n (fun x => w n x ^ 2) ((hw n).continuous.measurable.pow_const 2)
  have hgrad (n : ℕ) := hInt n (normGradSqFun (g n) (w n))
    (normGradSqFun_contMDiff (g n) (hw n)).continuous.measurable
  have hgraphmap (n : ℕ) : (τ n).map (fun x => (F' n x, w n x)) =
      (σ n).map (fun x => (G n x, w n x)) := by
    apply FiniteMeasure.toMeasure_injective
    simp only [τ, FiniteMeasure.toMeasure_map]
    exact Measure.map_map
      ((hF'm n).prodMk ((hw n).continuous.measurable.comp measurable_subtype_coe)) (hj n)
  refine ⟨v, hvm, huv, w, hw, hwc, fun n => by rw [hball n]; exact hws n,
    fun n => (hwi n).comp_measurable (hj n), ?_,
    fun n => (hEi n).comp_measurable (hj n), ?_, ?_⟩
  · simpa only [hscalar] using hwlim
  · intro ε hε
    simpa only [hgrad] using hElim ε hε
  · simpa only [hgraphmap] using hgraph

end RicciFlow.Analysis.Estimates
