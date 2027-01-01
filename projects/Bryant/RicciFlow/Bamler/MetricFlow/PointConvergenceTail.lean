/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PointConvergenceSubsequence

/-! # Convergence is unchanged by discarding a finite source prefix -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
universe u v
namespace Bamler.MetricFlow.Correspondence

/-- Discarding finitely many source indices preserves and reflects conjugate-flow
convergence, with the same truncations, measures, ambient spaces and retained set. -/
theorem conjugateFlowConvergesWithin_reindex_add_iff
    {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A J : Set ℝ}
    (C : Correspondence.{u, v} F A) (S : Option ℕ → Set ℝ) (hS : ∀ o, S o ⊆ I o)
    (μ : ∀ o, ((F o).restrict (hS o)).ConjugateHeatFlow) (N : ℕ) :
    ConjugateFlowConvergesWithin (C.reindex (Option.map (fun n => n + N)))
      (fun o => S (o.map (fun n => n + N)))
      (fun o => hS (o.map (fun n => n + N)))
      (fun o => μ (o.map (fun n => n + N))) J ↔
        ConjugateFlowConvergesWithin C S hS μ J := by
  constructor
  · rintro ⟨hJ, hJn, E, hE, hgood, hvol, hW⟩
    have hsub := tendsto_sub_atTop_nat N
    refine ⟨hJ, ?_, fun n => E (n - N), fun n => hE (n - N), ?_,
      hvol.comp hsub, ?_⟩
    · filter_upwards [hsub.eventually hJn, eventually_ge_atTop N] with n hn hN
      simpa only [Option.map_some, Nat.sub_add_cancel hN] using hn
    · filter_upwards [hsub.eventually hgood, eventually_ge_atTop N] with n hn hN
      simpa only [commonTimes, reindex, Option.map_some, Option.map_none,
        Nat.sub_add_cancel hN] using hn
    · intro ε hε
      filter_upwards [hsub.eventually (hW ε hε), eventually_ge_atTop N] with n hn hN
      have he := Nat.sub_add_cancel hN
      generalize hk : n - N = k at hn he ⊢
      subst n
      exact hn
  · intro h
    exact h.comp_strictMono (fun _ _ hab => Nat.add_lt_add_right hab N)

/-- Point convergence in the original correspondence is equivalent to convergence
along any finite tail, with the same limit point and retained set. -/
theorem pointConvergesWithin_reindex_add_iff
    {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A J : Set ℝ}
    (C : Correspondence.{u, v} F A) (T : ∀ o, I o) (x : ∀ o, (F o).Slice (T o)) (N : ℕ) :
    (C.reindex (Option.map (fun n => n + N))).PointConvergesWithin
      (fun o => T (o.map (fun n => n + N)))
      (fun o => x (o.map (fun n => n + N))) J ↔ C.PointConvergesWithin T x J := by
  constructor
  · intro h
    refine ⟨(tendsto_add_atTop_iff_nat N).mp h.1, ?_⟩
    intro a b hab
    exact (conjugateFlowConvergesWithin_reindex_add_iff
      (C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A)) _ _ _ N).mp (h.2 a b hab)
  · intro h
    exact h.comp_strictMono (fun _ _ hab => Nat.add_lt_add_right hab N)

end Bamler.MetricFlow.Correspondence
