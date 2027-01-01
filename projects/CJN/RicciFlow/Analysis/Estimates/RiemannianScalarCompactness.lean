/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.MeasuredScalarCompactness
import RicciFlow.Analysis.Estimates.RiemannianObservationMeasure
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.BallGradientLipschitz

/-! Actual buffered gradient control yields scalar compactness on the canonical
unit-volume-normalized observations. Local smoothness suffices. The larger map
domain, gradient buffer and observed inner ball remain distinct; convergence of
energies or limiting weak gradients is not asserted. -/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology NNReal BoundedContinuousFunction
namespace RicciFlow.Analysis.Estimates

open Bundle Manifold
open scoped Manifold ContDiff ENNReal ProbabilityTheory
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A uniform gradient bound on a buffered open ball constructs a scalar limit
on the actual unit-volume-normalized inner observations. The original maps on
the larger ball and one subsequence determine uniform, L2 and graph convergence. -/
theorem exists_riemannian_scalar_limit_of_buffered_gradient_bound
    (M : ℕ → Type*) [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
    [∀ n, IsManifold I ∞ (M n)] [∀ n, T2Space (M n)]
    [∀ n, T2Space (TangentBundle I (M n))] [∀ n, SigmaCompactSpace (M n)]
    [∀ n, ConnectedSpace (M n)]
    (g : ∀ n, SmoothRiemannianMetric I (M n)) (hg : ∀ n, RiemannianMetricComplete (g n))
    (o : ∀ n, M n) {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {S : Set Y} (hS : IsCompact S) {r R ρ : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hρ : 3 * r < ρ)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (F : ∀ n, riemannianClosedBallOf (g n) (o n) R → Y)
    (hImage : ∀ n x, F n x ∈ S)
    (hdist : ∀ n (x y : riemannianClosedBallOf (g n) (o n) R),
      |dist (F n x) (F n y) - (riemannianEDistOf (g n) (x : M n) y).toReal| ≤ δ n)
    (f : ∀ n, M n → ℝ) (L C : ℝ≥0)
    (hf : ∀ n, ContMDiffOn I 𝓘(ℝ, ℝ) 1 (f n) (riemannianBallOf (g n) (o n) ρ))
    (hgrad : ∀ n x, x ∈ riemannianBallOf (g n) (o n) ρ →
      Real.sqrt (normGradSqFun (g n) (f n) x) ≤ L)
    (hbound : ∀ n x, x ∈ riemannianClosedBallOf (g n) (o n) r → |f n x| ≤ C) :
    let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
    let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
    let σ (n : ℕ) : FiniteMeasure (riemannianClosedBallOf (g n) (o n) r) :=
      (riemannianVolumeMeasure I (M n) (g n) (riemannianBallOf (g n) (o n) r) /
        riemannianVolumeMeasure I (M n) (g n) (riemannianBallOf (g n) (o n) 1)).toNNReal •
        (riemannianBallProbability (g n) (hg n) (o n) r hr).toFiniteMeasure
    let G (n : ℕ) := F n ∘ Set.inclusion (show
      riemannianClosedBallOf (g n) (o n) r ⊆ riemannianClosedBallOf (g n) (o n) R from
      fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal hrR))
    (∀ n, Measurable (F n)) → ∀ (ν : FiniteMeasure Y),
    Tendsto (fun n => (σ n).map (G n)) atTop (𝓝 ν) →
    ∃ (ι : ℕ → ℕ) (_ : StrictMono ι) (φ : Y →ᵇ ℝ),
      LipschitzWith L φ ∧ (∀ y, |φ y| ≤ C) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ x : riemannianClosedBallOf (g (ι n)) (o (ι n)) r,
        |f (ι n) x - φ (G (ι n) x)| < ε) ∧
      (∀ n, Integrable (fun x : riemannianClosedBallOf (g (ι n)) (o (ι n)) r =>
        (f (ι n) x - φ (G (ι n) x)) ^ 2) (σ (ι n) : Measure _)) ∧
      Tendsto (fun n => ∫ x : riemannianClosedBallOf (g (ι n)) (o (ι n)) r,
        (f (ι n) x - φ (G (ι n) x)) ^ 2 ∂(σ (ι n) : Measure _)) atTop (𝓝 0) ∧
      (∀ n, Integrable (fun x : riemannianClosedBallOf (g (ι n)) (o (ι n)) r =>
        f (ι n) x ^ 2) (σ (ι n) : Measure _)) ∧
      Tendsto (fun n => ∫ x : riemannianClosedBallOf (g (ι n)) (o (ι n)) r,
        f (ι n) x ^ 2 ∂(σ (ι n) : Measure _)) atTop
        (𝓝 (∫ y, φ y ^ 2 ∂(ν : Measure Y))) ∧
      Tendsto (fun n => (σ (ι n)).map (fun x => (G (ι n) x, f (ι n) x))) atTop
        (𝓝 (ν.map (fun y => (y, φ y)))) ∧
      ∀ ψ : Y →ᵇ ℝ, Tendsto
        (fun n => ∫ x : riemannianClosedBallOf (g (ι n)) (o (ι n)) r,
          f (ι n) x * ψ (G (ι n) x) ∂(σ (ι n) : Measure _)) atTop
        (𝓝 (∫ y, φ y * ψ y ∂(ν : Measure Y))) := by
  let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
  let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
  dsimp only
  intro hFm ν hweak
  let σ (n : ℕ) : FiniteMeasure (riemannianClosedBallOf (g n) (o n) r) :=
    (riemannianVolumeMeasure I (M n) (g n) (riemannianBallOf (g n) (o n) r) /
      riemannianVolumeMeasure I (M n) (g n) (riemannianBallOf (g n) (o n) 1)).toNNReal •
      (riemannianBallProbability (g n) (hg n) (o n) r hr).toFiniteMeasure
  let inc (n : ℕ) := Set.inclusion (show
    riemannianClosedBallOf (g n) (o n) r ⊆ riemannianClosedBallOf (g n) (o n) R from
    fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal hrR))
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
  let : ∀ n, Nonempty (riemannianClosedBallOf (g n) (o n) r) := fun n =>
    ⟨⟨o n, by
      change riemannianEDistOf (g n) (o n) (o n) ≤ ENNReal.ofReal r
      rw [riemannianEDistOf_self]; exact bot_le⟩⟩
  have hGm (n : ℕ) : Measurable (G n) :=
    (hFm n).comp (measurable_subtype_coe.subtype_mk)
  have hGdist (n : ℕ) (x y : riemannianClosedBallOf (g n) (o n) r) :
      dist x y ≤ dist (G n x) (G n y) + δ n := by
    have hh := (abs_le.mp (hdist n (inc n x) (inc n y))).1
    have heq : (riemannianEDistOf (g n) (x : M n) y).toReal = dist x y := by
      rw [← he, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
      rfl
    change -(δ n) ≤ dist (G n x) (G n y) -
      (riemannianEDistOf (g n) (x : M n) y).toReal at hh
    rw [heq] at hh
    linarith
  have hLip (n : ℕ) : LipschitzWith L
      (fun x : riemannianClosedBallOf (g n) (o n) r => f n x) := by
    intro x y
    have hh := enorm_sub_le_edist_mul_of_ball_gradient_bound (g n) (hg n) (o n)
      hr.le hρ (hf n) (hgrad n) y.property x.property
    simpa only [edist_eq_enorm_sub, ← he, Subtype.edist_eq, edist_comm (y : M n) x,
      mul_comm] using hh
  exact exists_measured_lipschitz_limit_along_distance_approximations hS G hGm
    (fun n x => hImage n (inc n x)) δ hδ hδlim hGdist σ ν hweak
    (fun n x => f n x) L C hLip (fun n x => hbound n x x.property)

end RicciFlow.Analysis.Estimates
