/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartSubseq

/-! # The smooth convergence locus of the strict past ignores finite initial rows -/

noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Topology ENNReal
universe u v
namespace RicciFlow.VolumeDichotomy

/-- Put a strict-past smooth-convergence witness for the tail back on the full
family. Only the representative at the finitely many discarded rows is chosen anew. -/
theorem closedSmoothAt_of_finite_prefix {I : Option ℕ → Set ℝ}
    (P : ∀ o, MetricFlowPair.{u} (I o)) {A J : Set ℝ}
    (C : Correspondence.{u, v} (fun o => (P o).flow) A)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hc : RegularPartsCompatible P) (x : (P none).flow.SpaceTime)
    (past : ¬ IsGreatest (I none) (x.time : ℝ)) (n : ℕ)
    (smooth : IsSmoothAt (P := fun o => P (o.map (· + n)))
      (C.reindex (Option.map (· + n))) J (fun o => hI (o.map (· + n)))
      (fun o => hIn (o.map (· + n))) (fun o => hc (o.map (· + n))) x) :
    IsSmoothAt C J hI hIn hc x := by
  classical
  obtain ⟨w⟩ := smooth
  have inhabited (i : ℕ) : Nonempty (P (some i)).flow.SpaceTime := by
    obtain ⟨t, ht⟩ := (hIn (some i)).nonempty
    obtain ⟨p⟩ := (P (some i)).nonempty_slice ⟨t, ht⟩
    exact ⟨⟨⟨t, ht⟩, p⟩⟩
  let xs (i : ℕ) : (P (some i)).flow.SpaceTime :=
    if hi : n ≤ i then (Nat.sub_add_cancel hi) ▸ w.point (i - n)
    else (inhabited i).some
  have equal (j : ℕ) : xs (j + n) = w.point j := by
    simp only [xs, Nat.le_add_left, dite_true]
    exact eq_of_heq ((eqRec_heq (φ := fun i : ℕ => (P (some i)).flow.SpaceTime)
      _ _).trans (congr_arg_heq w.point (Nat.add_sub_cancel j n)))
  refine ⟨{
    scale := w.scale
    scale_pos := w.scale_pos
    point := xs
    converges := ?_
    regular := ?_
    unscathed := ?_
    curvature := ?_
    volume := ?_
    terminal := fun ht => (past ht).elim }⟩
  · apply pointConvergesWithin_of_tail n
    refine (pointConvergesWithin_congr (C := C.reindex (Option.map (· + n)))
      (X := extend (P := fun o => P (o.map (· + n))) x w.point) ?_ J).mp w.converges
    funext o
    cases o with
    | none => rfl
    | some j => exact (equal j).symm
  · apply Filter.eventually_of_eventually_add n
    simp only [equal]
    with_unfolding_all exact w.regular
  · apply Filter.eventually_of_eventually_add n
    simp only [equal]
    with_unfolding_all exact w.unscathed
  · apply Filter.eventually_of_eventually_add n
    simp only [equal]
    with_unfolding_all exact w.curvature
  · rw [← liminf_nat_add (fun i => regularBallVolume hI hIn hc (some i) (xs i) w.scale) n]
    simp only [equal]
    with_unfolding_all exact w.volume

end RicciFlow.VolumeDichotomy
