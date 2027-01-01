/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.ExhaustionScalarCompactness
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.BallGradientLipschitz

/-! Local gradient control on actual complete Riemannian members constructs
one continuous scalar limit on a compatible proper exhaustion. The buffer
condition is three times each observation radius, and all local bounds and
source indices are retained. No varying-space gradient identification is used. -/

noncomputable section
open Set Filter Metric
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
/-- Buffered gradient control constructs a single continuous scalar limit on
an entire compatible Riemannian exhaustion. Bounds may grow with the radius,
and all observations retain the same source subsequence and original maps. -/
theorem exists_scalar_limit_on_riemannian_exhaustion
    (M : ℕ → Type*) [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
    [∀ n, IsManifold I ∞ (M n)] [∀ n, T2Space (M n)]
    [∀ n, T2Space (TangentBundle I (M n))] [∀ n, SigmaCompactSpace (M n)]
    [∀ n, ConnectedSpace (M n)]
    (g : ∀ n, SmoothRiemannianMetric I (M n)) (hg : ∀ n, RiemannianMetricComplete (g n))
    (o : ∀ n, M n) {Y : Type*} [MetricSpace Y] [ProperSpace Y] (z : Y)
    (R ρ : ℕ → ℝ) (hR : ∀ m, 0 < R m) (hmono : StrictMono R)
    (hRtop : Tendsto R atTop atTop) (hρ : ∀ m, 3 * R m < ρ m)
    (F : ∀ m n, riemannianClosedBallOf (g n) (o n) (R m) → Y)
    (hImage : ∀ m n x, F m n x ∈ Metric.closedBall z (R m))
    (δ ε : ℕ → ℕ → ℝ) (hδ : ∀ m n, 0 ≤ δ m n)
    (hδlim : ∀ m, Tendsto (δ m) atTop (𝓝 0))
    (hεlim : ∀ m, Tendsto (ε m) atTop (𝓝 0))
    (hdist : ∀ m n (x y : riemannianClosedBallOf (g n) (o n) (R m)),
      |dist (F m n x) (F m n y) - (riemannianEDistOf (g n) (x : M n) y).toReal| ≤ δ m n)
    (hdense : ∀ m n y, y ∈ Metric.ball z (R m) → ∃ x, dist (F m n x) y ≤ δ m n)
    (hclose : ∀ m n x, dist (F m n x) (F (m + 1) n (Set.inclusion
      (show riemannianClosedBallOf (g n) (o n) (R m) ⊆
        riemannianClosedBallOf (g n) (o n) (R (m + 1)) from
        fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal (hmono.monotone (Nat.le_succ m))))
      x)) ≤ ε m n)
    (f : ∀ n, M n → ℝ) (L C : ℕ → ℝ≥0)
    (hf : ∀ m n, ContMDiffOn I 𝓘(ℝ, ℝ) 1 (f n) (riemannianBallOf (g n) (o n) (ρ m)))
    (hgrad : ∀ m n x, x ∈ riemannianBallOf (g n) (o n) (ρ m) →
      Real.sqrt (normGradSqFun (g n) (f n) x) ≤ L m)
    (hbound : ∀ m n x, x ∈ riemannianClosedBallOf (g n) (o n) (R m) → |f n x| ≤ C m) :
    ∃ (ι : ℕ → ℕ) (_ : StrictMono ι) (u : Y → ℝ), Continuous u ∧
      (∀ m, LipschitzOnWith (L (m + 1)) u (Metric.closedBall z (R m))) ∧
      (∀ m y, y ∈ Metric.closedBall z (R m) → |u y| ≤ C (m + 1)) ∧
      ∀ m η, 0 < η → ∀ᶠ n in atTop,
        ∀ x : riemannianClosedBallOf (g (ι n)) (o (ι n)) (R m),
          |f (ι n) x - u (F m (ι n) x)| < η := by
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
  let : ∀ m n, Nonempty (riemannianClosedBallOf (g n) (o n) (R m)) := fun m n =>
    ⟨⟨o n, by
      change riemannianEDistOf (g n) (o n) (o n) ≤ ENNReal.ofReal (R m)
      rw [riemannianEDistOf_self]; exact bot_le⟩⟩
  let j (m n : ℕ) := Set.inclusion
    (show riemannianClosedBallOf (g n) (o n) (R m) ⊆
      riemannianClosedBallOf (g n) (o n) (R (m + 1)) from
      fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal (hmono.monotone (Nat.le_succ m))))
  have hd (m n : ℕ) (x y : riemannianClosedBallOf (g n) (o n) (R m)) :
      dist x y ≤ dist (F m n x) (F m n y) + δ m n := by
    have hh := (abs_le.mp (hdist m n x y)).1
    have heq : (riemannianEDistOf (g n) (x : M n) y).toReal = dist x y := by
      rw [← he, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
      rfl
    rw [heq] at hh
    linarith
  have hLip (m n : ℕ) : LipschitzWith (L m)
      (fun x : riemannianClosedBallOf (g n) (o n) (R m) => f n x) := by
    intro x y
    have hh := enorm_sub_le_edist_mul_of_ball_gradient_bound (g n) (hg n) (o n)
      (hR m).le (hρ m) (hf m n) (hgrad m n) y.property x.property
    simpa only [edist_eq_enorm_sub, ← he, Subtype.edist_eq, edist_comm (y : M n) x,
      mul_comm] using hh
  exact exists_scalar_limit_on_compatible_exhaustion z R hmono hRtop F hImage j δ ε hδ
    hδlim hεlim hd hdense hclose (fun _ n x => f n x) (fun _ _ _ => rfl)
    L C hLip (fun m n x => hbound m n x x.property)

end RicciFlow.Analysis.Estimates
