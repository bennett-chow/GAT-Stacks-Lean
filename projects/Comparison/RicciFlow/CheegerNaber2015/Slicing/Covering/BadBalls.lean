/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Disjoint covering of the original bad balls

In equation (1.39), the selected balls have the exact prescribed singular
radii at their centers. Their sixfold enlargements cover every original
bad ball, while second countability makes the selected family countable.
-/

open Bundle Manifold Set MeasureTheory Metric
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry
open Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A bounded collection of positive prescribed Riemannian radii has a countable disjoint
subcollection whose sixfold enlargements cover the initial balls. -/
theorem exists_disjoint_riemannian_balls_covering_sixfold
    (g : SmoothRiemannianMetric I M) (S : Set M) (s : M → ℝ) {b : ℝ}
    (hpos : ∀ x ∈ S, 0 < s x) (hbound : ∀ x ∈ S, s x ≤ b) :
    ∃ C ⊆ S, C.Countable ∧ C.PairwiseDisjoint (fun x => riemannianBallOf g x (s x)) ∧
      ∀ x ∈ S, ∃ y ∈ C, riemannianBallOf g x (s x) ⊆ riemannianBallOf g y (6 * s y) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  let : SecondCountableTopology M := by
    let : SecondCountableTopology H := I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact H M
  have he (x y : M) : edist x y = riemannianEDistOf g x y :=
    IsRiemannianManifold.out (I := I) x y
  have hball (x : M) {r : ℝ} (hr : 0 < r) : ball x r = riemannianBallOf g x r := by
    ext y
    change dist y x < r ↔ riemannianEDistOf g x y < ENNReal.ofReal r
    rw [← he, edist_comm, edist_dist,
      ENNReal.ofReal_lt_ofReal_iff hr]
  obtain ⟨C, hC, hD, hcover⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    S id s b hbound 6 (by norm_num)
  refine ⟨C, hC, hD.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun x hx => ⟨x, mem_ball_self (hpos x (hC hx))⟩), ?_, ?_⟩
  · intro x hx y hy hxy
    change Disjoint (riemannianBallOf g x (s x)) (riemannianBallOf g y (s y))
    rw [← hball x (hpos x (hC hx)), ← hball y (hpos y (hC hy))]
    exact hD hx hy hxy
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := hcover x hx
    refine ⟨y, hy, ?_⟩
    rw [← hball x (hpos x hx), ← hball y (mul_pos (by norm_num) (hpos y (hC hy)))]
    exact hxy

end DifferentialGeometry
