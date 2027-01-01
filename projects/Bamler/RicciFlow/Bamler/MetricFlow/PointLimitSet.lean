/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PointConvergencePadding
/-! # Sets defined by eventual membership along every convergent point family
The complement retains the full-sequence, infinitely-many-index quantifiers.
Padding proves monotonicity under subsequences when a full approximant exists.
-/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ENNReal
universe u v
namespace Bamler.MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A J : Set ℝ}
  (C : Correspondence.{u, v} F A)

/-- Eventual source membership along every full convergent family. -/
def eventualPointLimit (S : ∀ n, Set (F (some n)).SpaceTime) (J : Set ℝ) :
    Set (F none).SpaceTime :=
  {z | ∀ x : ∀ o, (F o).SpaceTime, x none = z →
    C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) J →
      ∀ᶠ n in atTop, x (some n) ∈ S n}

theorem not_mem_eventualPointLimit_iff (S : ∀ n, Set (F (some n)).SpaceTime)
    (z : (F none).SpaceTime) :
    z ∉ C.eventualPointLimit S J ↔
      ∃ x : ∀ o, (F o).SpaceTime, x none = z ∧
        C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) J ∧
          ∃ᶠ n in atTop, x (some n) ∉ S n := by
  classical
  simp only [eventualPointLimit, mem_ofPred_eq, not_forall, exists_prop, not_eventually]

theorem eventualPointLimit_mono {S T : ∀ n, Set (F (some n)).SpaceTime}
    (hST : ∀ n, S n ⊆ T n) : C.eventualPointLimit S J ⊆ C.eventualPointLimit T J := by
  intro z hz x hx0 hx
  exact (hz x hx0 hx).mono fun n hn => hST n hn

theorem exists_pointConvergesWithin_mem_of_mem_eventualPointLimit
    {S : ∀ n, Set (F (some n)).SpaceTime} {z : (F none).SpaceTime}
    (hz : z ∈ C.eventualPointLimit S J)
    (happrox : ∃ x : ∀ o, (F o).SpaceTime, x none = z ∧
      C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) J) :
    ∃ x : ∀ o, (F o).SpaceTime, x none = z ∧
      C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) J ∧
        ∀ᶠ n in atTop, x (some n) ∈ S n := by
  obtain ⟨x, hx0, hx⟩ := happrox
  exact ⟨x, hx0, hx, hz x hx0 hx⟩

theorem mem_eventualPointLimit_reindex
    {S : ∀ n, Set (F (some n)).SpaceTime} {z : (F none).SpaceTime}
    (hz : z ∈ C.eventualPointLimit S J)
    (happrox : ∃ x : ∀ o, (F o).SpaceTime, x none = z ∧
      C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) J)
    {κ : ℕ → ℕ} (hκ : StrictMono κ) :
    z ∈ (C.reindex (Option.map κ)).eventualPointLimit (fun n => S (κ n)) J := by
  classical
  obtain ⟨x, rfl, hx⟩ := happrox
  intro y hy0 hy
  let X : ∀ o, (F o).SpaceTime := fun o => match o with
    | none => x none | some n => x (some n)
  let Y : ∀ o, (F (Option.map κ o)).SpaceTime := fun o => match o with
    | none => x none | some n => y (some n)
  have heX : X = x := by funext o; cases o <;> rfl
  have heY : Y = y := by
    funext o
    cases o
    · exact hy0.symm
    · rfl
  have hpad := SmoothConvergence.pointConvergesWithin_padSubseq (J := J) C (x none)
    (fun n => x (some n)) hκ (fun n => y (some n))
  change C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) J →
    (C.reindex (Option.map κ)).PointConvergesWithin
      (fun o => (Y o).time) (fun o => (Y o).point) J → _ at hpad
  rw [heX, heY] at hpad
  let Z : ∀ o, (F o).SpaceTime := fun o => match o with
    | none => x none
    | some n => SmoothConvergence.padSubseq (fun n => y (some n)) (fun n => x (some n)) n
  have hev := hz Z rfl (hpad hx hy)
  filter_upwards [hκ.tendsto_atTop.eventually hev] with n hn
  simpa only [Z, SmoothConvergence.padSubseq_apply hκ] using hn
end Bamler.MetricFlow.Correspondence
