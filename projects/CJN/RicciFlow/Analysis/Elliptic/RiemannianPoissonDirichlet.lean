/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.PoissonDirichletTesting
import RicciFlow.Analysis.Estimates.RiemannianVolumeObservation
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper

/-! Canonical Dirichlet test estimates on actual complete Riemannian members,
with the original approximation maps and weighted ball observations. Metric
compatibility, properness and the exact volume density are derived. -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology NNReal ENNReal ProbabilityTheory BoundedContinuousFunction

namespace RicciFlow.Analysis.Elliptic
open DifferentialGeometry Geometry.Operator Geometry.Connection Integral.Measure
  Geometry.Riemannian
open RicciFlow.Analysis.Estimates
open scoped ENNReal NNReal ProbabilityTheory BoundedContinuousFunction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Finite-energy Dirichlet tests on the actual limit observation control the
forcing of local Poisson solutions on complete Riemannian members. Both the
uniform bound and the positive-energy ratio retain original maps and weights. -/
theorem riemannian_poisson_dirichlet_test_estimates
    (M : ℕ → Type*) [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
    [∀ n, IsManifold I ∞ (M n)] [∀ n, T2Space (M n)]
    [∀ n, T2Space (TangentBundle I (M n))] [∀ n, SigmaCompactSpace (M n)]
    [∀ n, ConnectedSpace (M n)]
    (g : ∀ n, SmoothRiemannianMetric I (M n)) (hg : ∀ n, RiemannianMetricComplete (g n))
    (o : ∀ n, M n) {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (z : Y)
    {a R : ℝ} (hR : 0 < R) (haR : a < R)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (F : ∀ n, riemannianClosedBallOf (g n) (o n) R → Y)
    (hbase : ∀ n, F n ⟨o n, by
      change riemannianEDistOf (g n) (o n) (o n) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩ = z)
    (hdist : ∀ n (x y : riemannianClosedBallOf (g n) (o n) R),
      |dist (F n x) (F n y) - (riemannianEDistOf (g n) (x : M n) y).toReal| ≤ δ n)
    (hdense : ∀ n y, y ∈ Metric.ball z R → ∃ x, dist (F n x) y ≤ δ n)
    (u : ∀ n, M n → ℝ)
    (hu : ∀ n, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u n) (riemannianBallOf (g n) (o n) R))
    (c : ℕ → ℝ) {cLim : ℝ} (hc : Tendsto c atTop (𝓝 cLim))
    (hΔ : ∀ n x, x ∈ riemannianBallOf (g n) (o n) R →
      laplacian (LeviCivita (g n)) (g n) (u n) x = c n)
    (w : ℕ → ℝ≥0) :
    let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
    let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
    let σ (n : ℕ) := w n • (riemannianBallProbability (g n) (hg n) (o n) R hR).toFiniteMeasure
    (∀ n, Measurable (F n)) → ∀ (ν : FiniteMeasure Y),
    Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 ν) →
    (∀ n, Integrable (fun x : riemannianClosedBallOf (g n) (o n) R =>
      normGradSqFun (g n) (u n) x) (σ n : Measure _)) →
    ∀ (v : Lp ℝ 2 (ν : Measure Y)),
    cheegerEnergy (ν : Measure Y) v ≠ (⊤ : ℝ≥0∞) →
    (∀ᵐ y ∂(ν : Measure Y), y ∉ Metric.closedBall z a → v y = 0) →
    (∀ C : ℝ, (∀ᶠ n in atTop,
      (∫ x : riemannianClosedBallOf (g n) (o n) R, normGradSqFun (g n) (u n) x
        ∂(σ n : Measure _)) ≤ C) →
      (cLim * ∫ y, v y ∂(ν : Measure Y)) ^ 2 ≤
        2 * C * (cheegerEnergy (ν : Measure Y) v).toReal) ∧
    (0 < (cheegerEnergy (ν : Measure Y) v).toReal →
      ENNReal.ofReal ((cLim * ∫ y, v y ∂(ν : Measure Y)) ^ 2 /
        (2 * (cheegerEnergy (ν : Measure Y) v).toReal)) ≤
        Filter.liminf (fun n => ENNReal.ofReal
          (∫ x : riemannianClosedBallOf (g n) (o n) R, normGradSqFun (g n) (u n) x
            ∂(σ n : Measure _))) atTop) := by
  let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
  let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
  dsimp only
  intro hFm ν hweak hEi v hv hvsupp
  let σ (n : ℕ) :=
    w n • (riemannianBallProbability (g n) (hg n) (o n) R hR).toFiniteMeasure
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
  have hball (n : ℕ) : riemannianBallOf (g n) (o n) R = Metric.ball (o n) R := by
    ext x
    change riemannianEDistOf (g n) (o n) x < ENNReal.ofReal R ↔ dist x (o n) < R
    rw [← he, edist_dist, dist_comm (o n) x, ENNReal.ofReal_lt_ofReal_iff hR]
  let : ∀ n, ProperSpace (M n) := fun n =>
    ProperSpace.of_isCompact_closedBall_of_le 0 (fun p s hs => by
      rw [← hclosed n p s hs]
      exact (hg n).closedEBall_isCompact p s)
  let j (n : ℕ) : riemannianClosedBallOf (g n) (o n) R → Metric.closedBall (o n) R :=
    fun x => ⟨x, by simpa only [hclosed n (o n) R hR.le] using x.property⟩
  have hj (n : ℕ) : MeasurableEmbedding (j n) :=
    (Homeomorph.setCongr (hclosed n (o n) R hR.le)).measurableEmbedding
  let F' (n : ℕ) : Metric.closedBall (o n) R → Y :=
    fun x => F n ⟨x, by simpa only [hclosed n (o n) R hR.le] using x.property⟩
  have hF'm (n : ℕ) : Measurable (F' n) :=
    (hFm n).comp measurable_subtype_coe.subtype_mk
  let τ (n : ℕ) := (σ n).map (j n)
  have hτmap (n : ℕ) : (τ n).map (F' n) = (σ n).map (F n) := by
    apply FiniteMeasure.toMeasure_injective
    simp only [τ, FiniteMeasure.toMeasure_map, Measure.map_map (hF'm n) (hj n).measurable]
    rfl
  have hτlim : Tendsto (fun n => (τ n).map (F' n)) atTop (𝓝 ν) := by
    simpa only [hτmap] using hweak
  let d (n : ℕ) := w n /
    (riemannianVolumeMeasure I (M n) (g n) (riemannianBallOf (g n) (o n) R)).toNNReal
  have hτvol (n : ℕ) : (τ n : Measure (Metric.closedBall (o n) R)).map Subtype.val =
      d n • (riemannianVolumeMeasure I (M n) (g n)).restrict (Metric.ball (o n) R) := by
    change ((σ n : Measure (riemannianClosedBallOf (g n) (o n) R)).map (j n)).map
      Subtype.val = _
    rw [Measure.map_map measurable_subtype_coe (hj n).measurable, ← hball n]
    exact map_weighted_riemannianBallProbability_eq_smul_restrict (g n) (hg n) (o n) hR (w n)
  have hbase' (n : ℕ) : F' n ⟨o n, Metric.mem_closedBall_self hR.le⟩ = z := hbase n
  have hdist' (n : ℕ) (x y : Metric.closedBall (o n) R) :
      |dist (F' n x) (F' n y) - dist (x : M n) y| ≤ δ n := by
    have hh := hdist n
      ⟨x, by simpa only [hclosed n (o n) R hR.le] using x.property⟩
      ⟨y, by simpa only [hclosed n (o n) R hR.le] using y.property⟩
    simpa only [← he, edist_dist, ENNReal.toReal_ofReal dist_nonneg] using hh
  have hdense' (n : ℕ) (y : Y) (hy : y ∈ Metric.ball z R) :
      ∃ x, dist (F' n x) y ≤ δ n := by
    obtain ⟨x, hx⟩ := hdense n y hy
    exact ⟨j n x, hx⟩
  have hu' (n : ℕ) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u n) (Metric.ball (o n) R) := by
    rw [← hball n]
    exact hu n
  have hΔ' (n : ℕ) (x : M n) (hx : x ∈ Metric.ball (o n) R) :
      laplacian (LeviCivita (g n)) (g n) (u n) x = c n :=
    hΔ n x (by simpa only [hball n] using hx)
  have hEi' (n : ℕ) : Integrable
      (fun x : Metric.closedBall (o n) R => normGradSqFun (g n) (u n) x)
      (τ n : Measure _) := (hj n).integrable_map_iff.mpr (hEi n)
  have hInt (n : ℕ) :
      (∫ x : Metric.closedBall (o n) R, normGradSqFun (g n) (u n) x ∂(τ n : Measure _)) =
      ∫ x : riemannianClosedBallOf (g n) (o n) R,
        normGradSqFun (g n) (u n) x ∂(σ n : Measure _) :=
    (hj n).integral_map (fun x => normGradSqFun (g n) (u n) x)
  constructor
  · intro C hbound
    have hbound' : ∀ᶠ n in atTop,
        (∫ x : Metric.closedBall (o n) R, normGradSqFun (g n) (u n) x
          ∂(τ n : Measure _)) ≤ C := by simpa only [hInt] using hbound
    exact poisson_dirichlet_forcing_sq_le_uniform_energy_mul_cheegerEnergy M g he o z
      hR haR δ hδ hδlim F' hbase' hdist' hdense' u hu' c hc hΔ'
      τ d hτvol hF'm ν hτlim hEi' v hv hvsupp C hbound'
  · intro hpos
    have hh := poisson_dirichlet_forcing_sq_div_cheegerEnergy_le_liminf M g he o z
      hR haR δ hδ hδlim F' hbase' hdist' hdense' u hu' c hc hΔ'
      τ d hτvol hF'm ν hτlim hEi' v hv hvsupp hpos
    simpa only [hInt] using hh

end RicciFlow.Analysis.Elliptic
