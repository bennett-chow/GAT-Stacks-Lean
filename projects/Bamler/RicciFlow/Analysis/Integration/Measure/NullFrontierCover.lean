/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Finite local covers with negligible partition boundaries -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace RicciFlow.Analysis.Integration.Measure

/-- A compact set of finite measure admits a finite ball cover subordinate
to prescribed open neighborhoods, with every ball frontier null for the
measure restricted to that compact set. This controls overlap in tube estimates. -/
theorem exists_finite_null_frontier_cover
    {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) {K : Set X} (hK : IsCompact K) (hfinite : μ K < ⊤)
    (V : K → Set X) (hV : ∀ x, IsOpen (V x)) (hxV : ∀ x, (x : X) ∈ V x) :
    ∃ (U : K → Set X) (s : Finset K),
      (∀ x, IsOpen (U x) ∧ (x : X) ∈ U x ∧ IsCompact (closure (U x)) ∧
        closure (U x) ⊆ V x ∧ μ (frontier (U x) ∩ K) = 0) ∧
      K ⊆ ⋃ x ∈ s, U x := by
  classical
  let : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hfinite⟩
  have hlocal (x : K) : ∃ U : Set X,
      IsOpen U ∧ (x : X) ∈ U ∧ IsCompact (closure U) ∧
        closure U ⊆ V x ∧ μ (frontier U ∩ K) = 0 := by
    obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp ((hV x).mem_nhds (hxV x))
    obtain ⟨r, hr, hnull⟩ := exists_null_frontier_thickening (μ.restrict K) {x.val} hR
    rw [Metric.thickening_singleton] at hnull
    have hcl : closure (Metric.ball x.val r) ⊆ Metric.closedBall x.val r :=
      closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
    refine ⟨Metric.ball x.val r, Metric.isOpen_ball, Metric.mem_ball_self hr.1,
      (isCompact_closedBall x.val r).of_isClosed_subset isClosed_closure hcl,
      hcl.trans ((Metric.closedBall_subset_ball hr.2).trans hball), ?_⟩
    rwa [Measure.restrict_apply isClosed_frontier.measurableSet] at hnull
  choose U hU using hlocal
  have hcover : K ⊆ ⋃ x : K, U x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, (hU ⟨x, hx⟩).2.1⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U (fun x => (hU x).1) hcover
  exact ⟨U, s, hU, hs⟩

end RicciFlow.Analysis.Integration.Measure
