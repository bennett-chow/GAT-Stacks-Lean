/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Curvature.Algebraic.TensorMetric
import DifferentialGeometry.Geometry.Curvature.Bochner.OrthonormalFrameTrace
import DifferentialGeometry.Geometry.Curvature.Coordinates.RiemannTensorBridge
import DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.MEvolution

/-!
# Ricci trace of the moving-frame curvature reaction

We use Qin's forward reaction components. Positive sectional curvature
corresponds to a positive entry in slots (i, j, j, i).
-/

noncomputable section

namespace RicciFlow.ReactionTrace

open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow
open scoped _root_.Manifold ContDiff BigOperators

variable {ι : Type*} [Fintype ι]

-- BEGIN READER crossed_sum
/-- A skew pair in the first factor and the cyclic relation in the second
remove the crossed contraction by two interchanges of indices. -/
theorem crossed_sum (A C : ι → ι → ι → ℝ)
    (ha : ∀ i p q, A p i q = -A i p q)
    (hc : ∀ i p q, C i q p = C i p q + C p q i) :
    (∑ i, ∑ p, ∑ q, A i p q * C i q p) + (∑ i, ∑ p, ∑ q, C i p q * A i q p) =
      ∑ i, ∑ p, ∑ q, A i p q * C i p q := by
  have swap : (∑ i, ∑ p, ∑ q, C i p q * A i q p) = ∑ i, ∑ p, ∑ q, A i p q * C i q p := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have extra : (∑ i, ∑ p, ∑ q, A i p q * C p q i) = -(∑ i, ∑ p, ∑ q, A i p q * C i q p) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_congr rfl fun q _ => by rw [ha p i q, neg_mul]
  have split : (∑ i, ∑ p, ∑ q, A i p q * C i q p) =
      (∑ i, ∑ p, ∑ q, A i p q * C i p q) + (∑ i, ∑ p, ∑ q, A i p q * C p q i) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
    exact Finset.sum_congr rfl fun q _ => by rw [hc i p q, mul_add]
  rw [swap]
  rw [extra] at split
  linarith only [split]
-- END READER crossed_sum

/-- In the convention giving a positive 1221 component on a round sphere. -/
def ric (R : ι → ι → ι → ι → ℝ) (p q : ι) : ℝ := ∑ i, R i p q i

/-- Only the four algebraic symmetries used when tracing the reaction. -/
structure Curvature (R : ι → ι → ι → ι → ℝ) : Prop where
  first : ∀ i j k l, R i j k l = -R j i k l
  last : ∀ i j k l, R i j k l = -R i j l k
  pair : ∀ i j k l, R i j k l = R k l i j
  cyclic : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0

variable {R S : ι → ι → ι → ι → ℝ}

private theorem trace_last (h : Curvature R) (j k : ι) :
    (∑ i, hamiltonBComponent R i i j k) = -(∑ p, ∑ q, R j p q k * ric R p q) := by
  simp only [hamiltonBComponent, ric, Finset.sum_neg_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => ?_
  rw [h.last i p i q, h.last j p k q, neg_mul_neg, mul_comm]

-- BEGIN READER trace_reaction
/-- Tracing Qin's four-slot forward reaction gives exactly his Ricci reaction. -/
theorem trace_reaction (h : Curvature R) (j k : ι) :
    (∑ i, hamiltonRmReactionComponent R i j k i) =
      hamiltonRicciReactionComponent R (ric R) j k := by
  let A (i p q : ι) := R i p j q
  let C (i p q : ι) := R i p k q
  have hc (i p q : ι) : C i q p = C i p q + C p q i := by
    have b := h.cyclic i p q k
    rw [h.last i p q k, h.last p q i k, h.last q i p k, h.first q i k p] at b
    unfold C
    linarith only [b]
  have cancel := crossed_sum A C (fun i p q => h.first p i j q) hc
  have perm (u v : ι) : (∑ i, hamiltonBComponent R i u v i) =
      -(∑ i, ∑ p, ∑ q, R i p u q * R i q v p) := by
    simp only [hamiltonBComponent, Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
    exact Finset.sum_congr rfl fun q _ => by rw [h.pair v p i q]
  simp only [hamiltonRmReactionComponent, hamiltonRicciReactionComponent,
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [perm j k, perm k j, trace_last h j k]
  simp only [hamiltonBComponent, Finset.sum_neg_distrib]
  unfold A C at cancel
  rw [← cancel]
  ring
-- END READER trace_reaction

-- BEGIN READER trace_scalar
/-- A second trace yields twice the squared norm of the Ricci contraction. -/
theorem trace_scalar (h : Curvature R) :
    (∑ j, ∑ i, hamiltonRmReactionComponent R i j j i) =
      2 * ∑ p, ∑ q, (ric R p q) ^ 2 := by
  simp only [trace_reaction h, hamiltonRicciReactionComponent, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => by rw [← Finset.sum_mul, sq, ric]
-- END READER trace_scalar

omit [Fintype ι] in
private theorem curvature_add (h : Curvature R) (d : Curvature S) : Curvature (R + S) where
  first i j k l := by
    simp only [Pi.add_apply]
    rw [h.first i j k l, d.first i j k l, neg_add]
  last i j k l := by
    simp only [Pi.add_apply]
    rw [h.last i j k l, d.last i j k l, neg_add]
  pair i j k l := by
    simp only [Pi.add_apply]
    rw [h.pair i j k l, d.pair i j k l]
  cyclic i j k l := by
    simp only [Pi.add_apply]
    linarith only [h.cyclic i j k l, d.cyclic i j k l]

-- BEGIN READER trace_mixed
/-- The mixed reaction is the coefficient of the first power of the parameter
in the quadratic reaction at R + t S. It contains both product-rule terms. -/
theorem trace_mixed (h : Curvature R) (d : Curvature S) (j k : ι) :
    (∑ i, (hamiltonRmReactionComponent (R + S) i j k i -
      hamiltonRmReactionComponent R i j k i - hamiltonRmReactionComponent S i j k i)) =
      hamiltonRicciReactionComponent S (ric R) j k +
        hamiltonRicciReactionComponent R (ric S) j k := by
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, trace_reaction (curvature_add h d),
    trace_reaction h, trace_reaction d]
  simp only [hamiltonRicciReactionComponent, ric, Pi.add_apply, Finset.sum_add_distrib,
    add_mul, mul_add]
  ring
-- END READER trace_mixed

open DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [I.Boundaryless] [BoundarylessManifold I M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

-- BEGIN READER metric_trace_reaction
/-- For the curvature of an actual metric, the two reactions agree under
the Ricci trace in every orthonormal frame at a point. -/
theorem metric_trace_reaction (g : SmoothRiemannianMetric I M) (x : M)
    (e : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (j k : Fin (Module.finrank ℝ E)) :
    let A := fun a b c d => metricRm04StandardAt g x (e a) (e b) (e c) (e d)
    let r := fun p q => metricRicciAt g x (vec2 (e p) (e q))
    (∑ i, hamiltonRmReactionComponent A i j k i) = hamiltonRicciReactionComponent A r j k := by
  let A := fun a b c d => metricRm04StandardAt g x (e a) (e b) (e c) (e d)
  have h : IsAlgCurvForm (metricRm04StandardAt g x) :=
    mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)
  have symm : Curvature A :=
    ⟨fun a b c d => h.anti_first (e a) (e b) (e c) (e d),
      fun a b c d => h.anti_last (e a) (e b) (e c) (e d),
      fun a b c d => h.pair_swap (e a) (e b) (e c) (e d),
      fun a b c d => h.bianchi (e a) (e b) (e c) (e d)⟩
  have hr : ric A = fun p q => metricRicciAt g x (vec2 (e p) (e q)) := by
    funext p q
    rw [metricRicciAt_apply_eq_ricciTensor, ricciTensor_eq_orthonormal_trace g x (e p) (e q) e he]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (rm04_eq_inner_riem g x (e i) (e p) (e q) (e i)).trans (g.symm x _ _)
  exact (trace_reaction symm j k).trans
    (congrArg (fun D => hamiltonRicciReactionComponent A D j k) hr)
-- END READER metric_trace_reaction

end RicciFlow.ReactionTrace

end
