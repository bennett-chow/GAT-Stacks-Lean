/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CompatibleBlowdownWindows
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.WindowTowerPair

/-! # Gluing the finite blowdown windows on their joint conull time set -/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology NNReal ENNReal
namespace BryantBlueprint.SphericalEnd
universe u

theorem exists_mem_blowdownWindow {s : ℝ} (hs : s ≤ 0) : ∃ k, s ∈ blowdownWindow k := by
  obtain ⟨k, hk⟩ := exists_nat_ge (-s)
  exact ⟨k, by change -((k:ℝ)+1) ≤ s ∧ s ≤ 0; exact ⟨by linarith,hs⟩⟩

/-- Measured isometries between successive extracted limits retaining time zero. -/
structure BlowdownWindowChain (Q : ∀ n, MetricFlowPair.{u} (blowdownWindow n)) where
  adjacent : ∀ n, (Q n).AEIsometry ((Q (n+1)).restrict (monotone_blowdownWindow (Nat.le_succ n)))
  vertex : ∀ n, 0 ∈ (adjacent n).times

namespace BlowdownWindowChain
variable {Q : ∀ n, MetricFlowPair.{u} (blowdownWindow n)} (D : BlowdownWindowChain Q)

/-- Only countably many locally null exceptional sets are discarded. -/
def retained : Set ℝ := Iic 0 \ ⋃ k, (blowdownWindow k \ (D.adjacent k).times)

theorem retained_null : volume (Iic 0 \ D.retained) = 0 := by
  let E (n : ℕ) := blowdownWindow n \ (D.adjacent n).times
  have hn (n : ℕ) : volume (E n) = 0 := by
    refine measure_mono_null (t := (blowdownWindow n \ (Q n).times) ∪
      ((Q n).times \ (D.adjacent n).times)) ?_
      (measure_union_null (Q n).null_compl (D.adjacent n).null_left)
    intro s hs
    by_cases h : s ∈ (Q n).times
    · exact Or.inr ⟨h,hs.2⟩
    · exact Or.inl ⟨hs.1,h⟩
  apply measure_mono_null (t := ⋃ n, E n) _ (measure_iUnion_null hn)
  exact fun s hs => by
    by_contra h
    exact hs.2 ⟨hs.1,h⟩

theorem zero_retained : 0 ∈ D.retained :=
  ⟨mem_Iic.mpr le_rfl, fun h => by
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    exact hn.2 (D.vertex n)⟩

abbrev times (n : ℕ) := blowdownWindow n ∩ D.retained

theorem increasing : Monotone D.times :=
  fun _ _ h => inter_subset_inter_left _ (monotone_blowdownWindow h)

theorem mem_adjacent {n : ℕ} {s : ℝ} (hs : s ∈ D.times n) : s ∈ (D.adjacent n).times :=
  by_contra fun h => hs.2.2 (mem_iUnion_of_mem n ⟨hs.1,h⟩)

theorem times_subset (n : ℕ) : D.times n ⊆ (Q n).times :=
  fun _ hs => (D.adjacent n).subset_left (D.mem_adjacent hs)

theorem union_times : ⋃ n, D.times n = D.retained := by
  apply Subset.antisymm (iUnion_subset fun _ => inter_subset_right)
  intro s hs
  obtain ⟨k, hk⟩ := exists_mem_blowdownWindow hs.1
  exact mem_iUnion_of_mem k ⟨hk, hs⟩

/-- Consecutive common conull charts now give full isometries at *all*
actual times of the tower. -/
def tower : MeasuredWindowTower.{u} where
  times := D.times
  increasing := D.increasing
  flow n := (Q n).flow.restrict (D.times_subset n)
  law n := (Q n).conjugate.restrict _ (D.times_subset n)
  full n s := (Q n).fullSupport ⟨s, D.times_subset n s.2⟩
  next n := (D.adjacent n).iso.restrict (fun _ hs => D.mem_adjacent hs)
  next_law n s := (D.adjacent n).map_probability ⟨s, D.mem_adjacent s.2⟩

theorem domain_subset : D.tower.domain ⊆ Iic 0 := by
  change (⋃ n, D.times n) ⊆ _
  rw [D.union_times]
  exact sdiff_subset

theorem domain_null : volume (Iic 0 \ D.tower.domain) = 0 := by
  change volume (Iic 0 \ ⋃ n, D.times n) = 0
  rw [D.union_times]
  exact D.retained_null

/-- One genuine measured representative on the entire ancient interval. -/
def limitPair : MetricFlowPair.{u} (Iic 0) := D.tower.pair D.domain_subset D.domain_null

/-- At each finite depth the glued ancient representative agrees with that depth's
limit through an isometry of full kernel rows and distinguished probabilities. -/
def windowIsometry (n : ℕ) :
    (D.limitPair.restrict (show blowdownWindow n ⊆ Iic 0 from fun _ h => h.2)).AEIsometry (Q n)
    where
  times := D.times n
  subset_left _ h := ⟨h.1, mem_iUnion_of_mem n h⟩
  subset_right := D.times_subset n
  null_left := by
    have eq : (D.limitPair.restrict (show blowdownWindow n ⊆ Iic 0 from fun _ h => h.2)).times =
        D.times n := by
      change blowdownWindow n ∩ (⋃ k, D.times k) = blowdownWindow n ∩ D.retained
      rw [D.union_times]
    rw [eq, sdiff_self, measure_empty]
  null_right := measure_mono_null (t := Iic 0 \ D.retained) (fun s h =>
    ⟨((Q n).subset h.1).2, fun hh => h.2 ⟨(Q n).subset h.1,hh⟩⟩) D.retained_null
  iso := D.tower.stageIsometry n
  map_probability s := D.tower.map_probability ⟨s,mem_iUnion_of_mem n s.2⟩ s.2

theorem vertex_singleton (hQ : ∀ n, (Q n).HasSingletonSlice 0) :
    D.limitPair.HasSingletonSlice 0 := by
  have ht : 0 ∈ D.tower.domain := by
    change 0 ∈ ⋃ n, D.times n
    rw [D.union_times]
    exact D.zero_retained
  exact ⟨ht, (hQ (D.tower.first ⟨0,ht⟩)).2⟩

end BlowdownWindowChain
end BryantBlueprint.SphericalEnd
