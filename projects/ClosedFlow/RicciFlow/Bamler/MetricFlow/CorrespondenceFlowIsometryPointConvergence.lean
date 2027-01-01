/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceFlowIsometryConvergence
import RicciFlow.Bamler.MetricFlow.CorrespondenceFlowIsometryRestriction

/-! # Compact-interval and point convergence under transport along flow isometries

Bamler, *Compactness theory of the space of super Ricci flows*, arXiv 2008.09298v2
(`synthflow31-arxiv-2.tex`): flow isometries ("Isometry between metric flows", l.1019–1029);
convergence of conjugate heat flows within a correspondence on compact time-intervals
(`Def_CHF_convergence_within_CF`, journal Definition 6.7, l.3612–3626, the compact-interval
clause at l.3623); and convergence of points within a correspondence through the backward
kernels on the strict pasts (`Def_convergence_PP_measure`, l.3653–3669, the point form at
l.3661–3668).

Transporting a correspondence along flow isometries preserves both predicates, with the same
truncations, retained time set and terminal times. On each compact interval, restricting the
ambient time set commutes with the transport (`transportFlowIsometry_restrictTime`), and the
restricted predicate is transport invariant
(`conjugateFlowConvergesWithin_transportFlowIsometry_iff`). For points, the backward kernel flow
of a point is pushed by the restricted isometry to the backward kernel flow of its image
(`FlowIsometry.map_kernelFlowFrom`).
-/

set_option autoImplicit false

open Set
open scoped ENNReal Topology

universe u v

namespace Bamler.MetricFlow.Correspondence

/-- **Transport invariance of compact-interval convergence.** Transporting a correspondence
along a `FlowIsometry` over the common time sets `I o`, `e o : G o → F o`, preserves convergence
within it of conjugate heat flows on every compact interval `Icc a b` of the limit truncation
`S none`, uniformly over `J ∩ Icc a b`, once each restricted conjugate flow is pushed forward by
the restricted isometry. The tested intervals are those of the actual truncation `S none`. -/
theorem conjugateFlowConvergesWithinOnCompacts_transportFlowIsometry_iff
    {I : Option ℕ → Set ℝ} {F G : ∀ o, MetricFlow.{u} (I o)}
    {A : Set ℝ} (C : Correspondence.{u, v} F A)
    (e : ∀ o, FlowIsometry (G o) (F o))
    (S : Option ℕ → Set ℝ) (hS : ∀ o, S o ⊆ I o)
    (μ : ∀ o, ((G o).restrict (hS o)).ConjugateHeatFlow) (J : Set ℝ) :
    (C.transportFlowIsometry e).ConjugateFlowConvergesWithinOnCompacts S hS μ J ↔
      C.ConjugateFlowConvergesWithinOnCompacts S hS
        (fun o => ((e o).restrict (hS o)).mapConjugateHeatFlow (μ o)) J := by
  unfold ConjugateFlowConvergesWithinOnCompacts
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun _ => ?_
  rw [transportFlowIsometry_restrictTime]
  exact conjugateFlowConvergesWithin_transportFlowIsometry_iff (C.restrictTime _) e S hS μ _

/-- **Transport invariance of point convergence.** Transporting a correspondence
along a `FlowIsometry` over the common time sets `I o`, `e o : G o → F o`, preserves convergence
within it of points `x o` at the terminal times `T o`, uniformly over `J`, once each terminal
point is replaced by its image under the slice isometry at `T o`. The terminal times and the
strict pasts `I o ∩ Iio (T o)` are unchanged. -/
theorem pointConvergesWithin_transportFlowIsometry_iff
    {I : Option ℕ → Set ℝ} {F G : ∀ o, MetricFlow.{u} (I o)}
    {A : Set ℝ} (C : Correspondence.{u, v} F A)
    (e : ∀ o, FlowIsometry (G o) (F o))
    (T : ∀ o, I o) (x : ∀ o, (G o).Slice (T o)) (J : Set ℝ) :
    (C.transportFlowIsometry e).PointConvergesWithin T x J ↔
      C.PointConvergesWithin T (fun o => (e o).slice (T o) (x o)) J := by
  rw [pointConvergesWithin_iff, pointConvergesWithin_iff]
  refine and_congr_right fun _ => ?_
  rw [conjugateFlowConvergesWithinOnCompacts_transportFlowIsometry_iff]
  simp only [FlowIsometry.map_kernelFlowFrom]

end Bamler.MetricFlow.Correspondence
