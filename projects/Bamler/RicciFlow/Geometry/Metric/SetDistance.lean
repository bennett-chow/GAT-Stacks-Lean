/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex - assisted)
-/
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Distances to sets for an explicit Riemannian metric

Definitions retain extended distances. The real conversions are used only with
proved finiteness for nonempty sets on preconnected manifolds.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal NNReal
namespace DifferentialGeometry
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Actual extended distance from a point to a set, for an explicit metric. -/
def riemannianInfEDist (g : SmoothRiemannianMetric I M) (x : M) (A : Set M) : ℝ≥0∞ :=
  ⨅ y ∈ A, riemannianEDistOf g x y
/-- Actual extended separation of two sets, the infimum of all pairwise distances. -/
def riemannianSetEDist (g : SmoothRiemannianMetric I M) (A B : Set M) : ℝ≥0∞ :=
  ⨅ y ∈ B, riemannianInfEDist g y A
/-- Real distance to a set. Finiteness is proved before using this conversion. -/
def riemannianInfDist (g : SmoothRiemannianMetric I M) (x : M) (A : Set M) : ℝ :=
  (riemannianInfEDist g x A).toReal
/-- Real separation of sets. Nonempty sets in a connected manifold have finite separation. -/
def riemannianSetDist (g : SmoothRiemannianMetric I M) (A B : Set M) : ℝ :=
  (riemannianSetEDist g A B).toReal

/-- Distance to a nonempty set is finite on a preconnected manifold. -/
theorem riemannianInfEDist_ne_top [PreconnectedSpace M]
    (g : SmoothRiemannianMetric I M) (x : M) {A : Set M} (hA : A.Nonempty) :
    riemannianInfEDist g x A ≠ ⊤ := by
  obtain ⟨y,hy⟩ := hA
  exact ne_top_of_le_ne_top (riemannianEDistOf_ne_top g x y)
    (iInf_le_of_le y (iInf_le _ hy))

/-- Separation of two nonempty sets is finite on a preconnected manifold. -/
theorem riemannianSetEDist_ne_top [PreconnectedSpace M]
    (g : SmoothRiemannianMetric I M) {A B : Set M} (hA : A.Nonempty) (hB : B.Nonempty) :
    riemannianSetEDist g A B ≠ ⊤ := by
  obtain ⟨y,hy⟩ := hB
  exact ne_top_of_le_ne_top (riemannianInfEDist_ne_top g y hA)
    (iInf_le_of_le y (iInf_le _ hy))

/-- The explicit distance - to - set function is truly 1 - Lipschitz. -/
theorem riemannianInfDist_lipschitz [RegularSpace M] [PreconnectedSpace M]
    (g : SmoothRiemannianMetric I M) (A : Set M) :
    ∀ x y, edist (riemannianInfDist g x A) (riemannianInfDist g y A) ≤
      riemannianEDistOf g x y := by
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  intro x y
  change edist (Metric.infDist x A) (Metric.infDist y A) ≤ edist x y
  simpa using (Metric.lipschitz_infDist_pt A x y)

/-- Distance to a set vanishes at every point of the set. -/
theorem riemannianInfDist_zero_of_mem (g : SmoothRiemannianMetric I M)
    {A : Set M} {x : M} (hx : x ∈ A) : riemannianInfDist g x A = 0 := by
  have hz : riemannianInfEDist g x A = 0 := by
    apply le_antisymm _ bot_le
    exact iInf_le_of_le x (iInf_le_of_le hx (by exact (riemannianEDistOf_self g x).le))
  simp [riemannianInfDist,hz]

/-- Set separation bounds the distance to the first set at every point in the second. -/
theorem riemannianSetDist_le_infDist [PreconnectedSpace M]
    (g : SmoothRiemannianMetric I M) {A B : Set M} (hA : A.Nonempty)
    {x : M} (hx : x ∈ B) : riemannianSetDist g A B ≤ riemannianInfDist g x A :=
  ENNReal.toReal_mono (riemannianInfEDist_ne_top g x hA)
    (iInf_le_of_le x (iInf_le _ hx))

/-- The real set separation is always nonnegative. -/
theorem riemannianSetDist_nonneg (g : SmoothRiemannianMetric I M) (A B : Set M) :
    0 ≤ riemannianSetDist g A B := ENNReal.toReal_nonneg
end DifferentialGeometry
namespace DifferentialGeometry
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
/-- Every pair of points bounds the actual set separation from above. -/
theorem riemannianSetEDist_le_of_mem (g : SmoothRiemannianMetric I M)
    {A B : Set M} {x y : M} (hx : x ∈ A) (hy : y ∈ B) :
    riemannianSetEDist g A B ≤ riemannianEDistOf g x y := by
  calc
    _ ≤ riemannianEDistOf g y x :=
      iInf_le_of_le y (iInf_le_of_le hy (iInf_le_of_le x (iInf_le _ hx)))
    _ = _ := riemannianEDistOf_comm g y x
/-- Separation is symmetric, including empty sets and infinite distances. -/
theorem riemannianSetEDist_comm (g : SmoothRiemannianMetric I M) (A B : Set M) :
    riemannianSetEDist g A B = riemannianSetEDist g B A := by
  apply le_antisymm
  · exact le_iInf (fun x => le_iInf (fun hx => le_iInf
      (fun y => le_iInf (fun hy => riemannianSetEDist_le_of_mem g hx hy))))
  · exact le_iInf (fun y => le_iInf (fun hy => le_iInf
      (fun x => le_iInf (fun hx => riemannianSetEDist_le_of_mem g hy hx))))
/-- The real - valued separation is symmetric. -/
theorem riemannianSetDist_comm (g : SmoothRiemannianMetric I M) (A B : Set M) :
    riemannianSetDist g A B = riemannianSetDist g B A := by
  simp only [riemannianSetDist,riemannianSetEDist_comm g A B]
/-- A lower bound on every pairwise distance bounds the set separation. -/
theorem le_riemannianSetDist [PreconnectedSpace M] (g : SmoothRiemannianMetric I M)
    {A B : Set M} (hA : A.Nonempty) (hB : B.Nonempty) {d : ℝ}
    (hd : ∀ x ∈ A, ∀ y ∈ B, d ≤ (riemannianEDistOf g x y).toReal) :
    d ≤ riemannianSetDist g A B := by
  apply (ENNReal.ofReal_le_iff_le_toReal (riemannianSetEDist_ne_top g hA hB)).mp
  refine le_iInf (fun y => le_iInf (fun hy => le_iInf (fun x => le_iInf (fun hx => ?_))))
  apply (ENNReal.ofReal_le_iff_le_toReal (riemannianEDistOf_ne_top g y x)).mpr
  rw [riemannianEDistOf_comm g y x]
  exact hd x hx y hy
end DifferentialGeometry
