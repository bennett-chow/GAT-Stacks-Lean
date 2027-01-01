/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FlowIsometry
import RicciFlow.Bamler.MetricFlow.Pair

/-! # Isometric identifications of increasing measured time windows -/

noncomputable section
open Set MeasureTheory ProbabilityTheory
namespace Bamler.MetricFlow
universe u

/-- Full measured flows on increasing sets of actual times. Only the
isomorphisms between consecutive stages are required as input. -/
structure MeasuredWindowTower where
  times : ℕ → Set ℝ
  increasing : Monotone times
  flow : ∀ k, MetricFlow.{u} (times k)
  law : ∀ k, (flow k).ConjugateHeatFlow
  full : ∀ k t, ((law k).probability t : Measure ((flow k).Slice t)).support = univ
  next : ∀ k, FlowIsometry (flow k) ((flow (k+1)).restrict (increasing (Nat.le_succ k)))
  next_law : ∀ k t, (((law k).probability t : Measure ((flow k).Slice t)).map
    ((next k).slice t)) = ((law (k+1)).probability ⟨t, increasing (Nat.le_succ k) t.2⟩ :
      Measure ((flow (k+1)).Slice _))

namespace MeasuredWindowTower
variable (T : MeasuredWindowTower.{u})

/-- The measured slice identifications along the finite chain of adjacent windows. -/
def between {m n : ℕ} (h : m ≤ n) :
    FlowIsometry (T.flow m) ((T.flow n).restrict (T.increasing h)) :=
  Nat.leRec (motive := fun n h =>
    FlowIsometry (T.flow m) ((T.flow n).restrict (T.increasing h)))
    (FlowIsometry.refl _) (fun {k} h e => e.trans ((T.next k).restrict (T.increasing h))) h

theorem between_refl (m : ℕ) : T.between (le_refl m) = FlowIsometry.refl _ := by
  unfold between
  apply Nat.leRec_self

theorem between_succ {m n : ℕ} (h : m ≤ n) :
    T.between (Nat.le_succ_of_le h) =
      (T.between h).trans ((T.next n).restrict (T.increasing h)) := by
  unfold between
  apply Nat.leRec_succ

theorem between_trans_apply {m n p : ℕ} (hm : m ≤ n) (hn : n ≤ p)
    (s : T.times m) (x : (T.flow m).Slice s) :
    (T.between (hm.trans hn)).slice s x =
      (T.between hn).slice ⟨s, T.increasing hm s.2⟩ ((T.between hm).slice s x) := by
  induction p, hn using Nat.le_induction with
  | base => rw [T.between_refl]; rfl
  | succ p h ih =>
    rw [T.between_succ (hm.trans h), T.between_succ h]
    exact congrArg ((T.next p).slice ⟨s, T.increasing (hm.trans h) s.2⟩) ih

theorem between_law {m n : ℕ} (h : m ≤ n) (s : T.times m) :
    (((T.law m).probability s : Measure ((T.flow m).Slice s)).map ((T.between h).slice s)) =
      ((T.law n).probability ⟨s, T.increasing h s.2⟩ : Measure ((T.flow n).Slice _)) := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [T.between_refl]
    exact Measure.map_id
  | succ n h ih =>
    rw [T.between_succ h]
    let z : T.times n := ⟨s, T.increasing h s.2⟩
    exact (Measure.map_map ((T.next n).measurable_slice z)
      ((T.between h).measurable_slice s)).symm.trans
      ((congrArg (Measure.map ((T.next n).slice z)) ih).trans (T.next_law n z))

/-- Global actual time domain of the tower. -/
abbrev domain := ⋃ n, T.times n

/-- Earliest stage carrying the time. -/
def first (s : T.domain) : ℕ := by
  classical
  exact Nat.find (mem_iUnion.mp s.2)

theorem mem_first (s : T.domain) : s.val ∈ T.times (T.first s) := by
  classical
  exact Nat.find_spec (mem_iUnion.mp s.2)

theorem first_le (s : T.domain) {n : ℕ} (hs : s.val ∈ T.times n) : T.first s ≤ n := by
  classical
  exact Nat.find_min' (mem_iUnion.mp s.2) hs

/-- The global fiber uses the complete metric, Borel structure and measure
of a single chosen stage. -/
abbrev Fiber (s : T.domain) := (T.flow (T.first s)).Slice ⟨s, T.mem_first s⟩

/-- Embedding the chosen fiber onto the fiber of any stage carrying the time. -/
def identify (s : T.domain) {n : ℕ} (hs : s.val ∈ T.times n) :
    T.Fiber s ≃ᵢ (T.flow n).Slice ⟨s, hs⟩ :=
  (T.between (T.first_le s hs)).slice ⟨s, T.mem_first s⟩

theorem identify_later (s : T.domain) {m n : ℕ} (hs : s.val ∈ T.times m) (h : m ≤ n)
    (x : T.Fiber s) :
    T.identify s (T.increasing h hs) x = (T.between h).slice ⟨s, hs⟩ (T.identify s hs x) :=
  T.between_trans_apply (T.first_le s hs) h _ x

end MeasuredWindowTower
end Bamler.MetricFlow
