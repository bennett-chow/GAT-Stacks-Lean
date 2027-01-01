/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.Topology.MetricSpace.Closeds

/-! Measurable compact approximation using finite nearest-point choices. -/

noncomputable section
open Set Metric TopologicalSpace MeasureTheory
open scoped ENNReal
namespace Metric

theorem exists_measurable_approximation_to_compact
    {A : Type*} [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
    (L : NonemptyCompacts A) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : A → L, Measurable f ∧ ∀ x,
      dist x (f x : A) < infDist x (L : Set A) + ε := by
  classical
  let g : ℕ → A := fun n => (denseSeq L n : A)
  have hcover : (univ : Set L) ⊆ ⋃ n, ball (denseSeq L n) ε := by
    intro x _
    obtain ⟨n, hn⟩ := (denseRange_denseSeq L).exists_dist_lt x hε
    exact mem_iUnion.mpr ⟨n, by
      change dist x (denseSeq L n) < ε
      simpa only [dist_comm] using hn⟩
  obtain ⟨s, hs⟩ := (isCompact_univ : IsCompact (univ : Set L)).elim_finite_subcover
    (fun n => ball (denseSeq L n) ε) (fun _ => isOpen_ball) hcover
  let N := s.sup id
  let a : SimpleFunc A A := SimpleFunc.nearestPt g N
  have ha (x : A) : a x ∈ L := by
    change g (SimpleFunc.nearestPtInd g N x) ∈ L
    exact (denseSeq L _).property
  let f (x : A) : L := ⟨a x, ha x⟩
  refine ⟨f, a.measurable.subtype_mk, fun x => ?_⟩
  obtain ⟨z, hz, hdist⟩ := L.isCompact.exists_infDist_eq_dist L.nonempty x
  obtain ⟨n, hn, hzn⟩ := mem_iUnion₂.mp (hs (show (⟨z, hz⟩ : L) ∈ univ by trivial))
  have hnN : n ≤ N := Finset.le_sup (f := id) hn
  have hnear : dist (a x) x ≤ dist (g n) x := by
    exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp
      (by simpa only [edist_dist] using SimpleFunc.edist_nearestPt_le g x hnN)
  have hzx : dist z (g n) < ε := hzn
  calc
    dist x (f x : A) = dist (a x) x := dist_comm _ _
    _ ≤ dist (g n) x := hnear
    _ ≤ dist (g n) z + dist z x := dist_triangle _ _ _
    _ < infDist x (L : Set A) + ε := by
      rw [hdist, dist_comm (g n) z, dist_comm z x]
      linarith
end Metric
