/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.OriginalLocalCoordinateCompactness
import CheegerColdingNaber.Geometry.Metric.BallGradientLipschitz
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import Mathlib.Tactic

/-! Original smooth coordinate compactness from actual buffered gradient bounds. -/
noncomputable section
open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Actual C1 coordinates with fixed-radius gradient bounds have one locally
Lipschitz limit along all original coherent approximation maps. Bounds are
allowed to grow with radius; neither harmonicity nor vanishing Hessian/Gram
errors are assumptions of this compactness result. -/
theorem exists_original_local_coordinate_limit_of_gradient_bounds
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (u : ∀ i, M i → ℝ) (hu0 : ∀ i, u i (o i) = 0)
    {Z : Type*} [MetricSpace Z] [ProperSpace Z] (p : Z)
    (R ρ : ℕ → ℝ) (hR : ∀ m, 0 ≤ R m) (hρ : ∀ m, 3 * R m < ρ m)
    (hmono : Monotone R) (hRtop : Tendsto R atTop atTop)
    (A : ∀ m i, riemannianClosedBallOf (g i) (o i) (R m) → Z)
    (hbase : ∀ m i, A m i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal (R m)
      rw [riemannianEDistOf_self]; exact bot_le⟩ = p)
    (δ ε : ℕ → ℕ → ℝ)
    (hδ : ∀ m, Tendsto (δ m) atTop (𝓝 0))
    (hε : ∀ m, Tendsto (ε m) atTop (𝓝 0))
    (hdis : ∀ m i x y, |dist (A m i x) (A m i y) -
      (riemannianEDistOf (g i) (x : M i) (y : M i)).toReal| ≤ δ m i)
    (hdense : ∀ m i z, z ∈ ball p (R m) → ∃ x, dist (A m i x) z ≤ δ m i)
    (hoverlap : ∀ m i x, dist (A m i x) (A (m + 1) i
      (Set.inclusion (show riemannianClosedBallOf (g i) (o i) (R m) ⊆
        riemannianClosedBallOf (g i) (o i) (R (m + 1)) from
          fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal (hmono (Nat.le_succ m)))) x)) ≤
      ε m i)
    (K : ℕ → ℝ≥0)
    (hgrad : ∀ m, ∀ᶠ i in atTop,
      ContMDiffOn I 𝓘(ℝ, ℝ) 1 (u i) (riemannianBallOf (g i) (o i) (ρ m)) ∧
      ∀ x ∈ riemannianBallOf (g i) (o i) (ρ m),
        Real.sqrt ((g i).inner x (gradFun (g i) (u i) x) (gradFun (g i) (u i) x)) ≤ K m) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : Z → ℝ,
      Continuous v ∧ v p = 0 ∧
      (∀ m, LipschitzOnWith (K m) v (ball p (R m))) ∧
      ∀ m, ∀ a : ℝ, 0 < a → ∀ᶠ i in atTop,
        ∀ x : riemannianClosedBallOf (g (φ i)) (o (φ i)) (R m),
          |u (φ i) x - v (A m (φ i) x)| ≤ a := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
    fun i => Manifold.metrizableSpace I (M i)
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  have hclosed (m i : ℕ) : riemannianClosedBallOf (g i) (o i) (R m) =
      closedBall (o i) (R m) := by
    ext x
    change edist (o i) x ≤ ENNReal.ofReal (R m) ↔ dist x (o i) ≤ R m
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (hR m), dist_comm]
  let lift : ∀ m i, closedBall (o i) (R m) →
      riemannianClosedBallOf (g i) (o i) (R m) :=
    fun m i x => ⟨x, (hclosed m i).symm ▸ x.property⟩
  let F : ∀ m i, closedBall (o i) (R m) → Z := fun m i x => A m i (lift m i x)
  have hFbase (m i : ℕ) : F m i ⟨o i, mem_closedBall_self (hR m)⟩ = p := hbase m i
  have hFdis (m i : ℕ) (x y : closedBall (o i) (R m)) :
      |dist (F m i x) (F m i y) - dist x y| ≤ δ m i :=
    hdis m i (lift m i x) (lift m i y)
  have hFdense (m i : ℕ) (z : Z) (hz : z ∈ ball p (R m)) :
      ∃ x, dist (F m i x) z ≤ δ m i := by
    obtain ⟨x, hx⟩ := hdense m i z hz
    exact ⟨⟨x, (hclosed m i) ▸ x.property⟩, hx⟩
  have hFoverlap (m i : ℕ) (x : closedBall (o i) (R m)) : dist (F m i x)
      (F (m + 1) i (Set.inclusion
        (closedBall_subset_closedBall (hmono (Nat.le_succ m))) x)) ≤ ε m i :=
    hoverlap m i (lift m i x)
  have hLip (m : ℕ) : ∀ᶠ i in atTop,
      LipschitzOnWith (K m) (u i) (closedBall (o i) (R m)) := by
    filter_upwards [hgrad m] with i hi
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hh := enorm_sub_le_edist_mul_of_ball_gradient_bound (g i) (hg i) (o i)
      (hR m) (hρ m) hi.1 hi.2 ((hclosed m i).symm ▸ hx) ((hclosed m i).symm ▸ hy)
    have hh' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (riemannianEDistOf_ne_top (g i) x y) ENNReal.coe_ne_top) hh
    simp only [toReal_enorm, Real.norm_eq_abs, ENNReal.toReal_mul] at hh'
    change |u i y - u i x| ≤ dist x y * (K m : ℝ) at hh'
    simpa only [Real.dist_eq, abs_sub_comm, mul_comm] using hh'
  obtain ⟨φ, hφ, v, hv, hv0, hvlip, hc, _⟩ :=
    exists_original_local_coordinate_limit_on_exhaustion M o p R hR hmono hRtop
      F hFbase δ ε hδ hε hFdis hFdense hFoverlap u hu0 K hLip
  refine ⟨φ, hφ, v, hv, hv0, hvlip, ?_⟩
  intro m a ha
  filter_upwards [hc m a ha] with i hi
  intro x
  simpa only [Real.dist_eq] using hi ⟨x, (hclosed m (φ i)) ▸ x.property⟩
end DifferentialGeometry
