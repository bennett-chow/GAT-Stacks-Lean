/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.MeasureConvergenceWithin
import RicciFlow.Bamler.MetricFlow.ConjugateFlowTimewise

/-! # Point convergence along a subsequence in the same correspondence -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
universe u v
namespace Bamler.MetricFlow.Correspondence

/-- Reindex the original points, times, kernels and correspondence along any
strictly increasing subsequence, preserving the entire retained set. -/
theorem PointConvergesWithin.comp_strictMono
    {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A J : Set ℝ}
    {C : Correspondence.{u, v} F A} {T : ∀ o, I o} {x : ∀ o, (F o).Slice (T o)}
    (h : C.PointConvergesWithin T x J) {κ : ℕ → ℕ} (hκ : StrictMono κ) :
    (C.reindex (Option.map κ)).PointConvergesWithin
      (fun o => T (o.map κ)) (fun o => x (o.map κ)) J := by
  refine ⟨h.1.comp hκ.tendsto_atTop, fun a b hab => ?_⟩
  exact (h.2 a b hab).comp_strictMono hκ

end Bamler.MetricFlow.Correspondence
