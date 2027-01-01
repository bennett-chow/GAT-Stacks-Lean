/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.AdjoinRightLimitTime
import RicciFlow.Bamler.MetricFlow.FutureCompletion
/-! # Future completion when exactly one time is missing -/
open Set
open scoped NNReal
universe u
namespace Bamler.MetricFlow
/-- If the right-limit closure adds exactly one missing time, there is an actual
future completion with the original concentration constant. The new kernel data,
future continuity and full support are all supplied by the one-time producer. -/
theorem exists_futureCompletion_of_single_missing_time
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    {a : ℝ} (haI : a ∉ I) (hdom : rightLimitClosure I = {a} ∪ I) :
    ∃ C : FutureCompletion F, C.concentrationConstant = H := by
  have ha : a ∈ rightLimitClosure I := by rw [hdom]; exact Or.inl rfl
  obtain ⟨P, hP, e, hc, hs, _⟩ := F.exists_adjoin_right_limit_time hF ha haI
  have only_new (t : ({a} ∪ I : Set ℝ)) (ht : (t : ℝ) ∉ I) : t = ⟨a, Or.inl rfl⟩ :=
    Subtype.ext (t.property.resolve_right ht)
  have hex : ∃ Q : MetricFlow.{u} ({a} ∪ I), Q.IsHConcentrated H ∧
      Nonempty (FlowIsometricEmbedding F Q (fun _ ht => Or.inr ht)) ∧
      (∀ t : ({a} ∪ I : Set ℝ), (t : ℝ) ∉ I → Q.IsFutureContinuousAt t) ∧
      (∀ t : ({a} ∪ I : Set ℝ), (t : ℝ) ∉ I → Q.sliceSupport t = univ) := by
    refine ⟨P, hP, e, ?_, ?_⟩
    · intro t ht; rw [only_new t ht]; exact hc
    · intro t ht; rw [only_new t ht]; exact hs
  have hex' : ∃ Q : MetricFlow.{u} (rightLimitClosure I), Q.IsHConcentrated H ∧
      Nonempty (FlowIsometricEmbedding F Q (subset_rightLimitClosure I)) ∧
      (∀ t : rightLimitClosure I, (t : ℝ) ∉ I → Q.IsFutureContinuousAt t) ∧
      (∀ t : rightLimitClosure I, (t : ℝ) ∉ I → Q.sliceSupport t = univ) := by
    have transport (J : Set ℝ) (hIJ : I ⊆ J) (hJ : J = {a} ∪ I) :
        ∃ Q : MetricFlow.{u} J, Q.IsHConcentrated H ∧
          Nonempty (FlowIsometricEmbedding F Q hIJ) ∧
          (∀ t : J, (t : ℝ) ∉ I → Q.IsFutureContinuousAt t) ∧
          (∀ t : J, (t : ℝ) ∉ I → Q.sliceSupport t = univ) := by
      subst J
      exact hex
    exact transport _ (subset_rightLimitClosure I) hdom
  obtain ⟨Q, hQ, ⟨eQ⟩, hcQ, hsQ⟩ := hex'
  exact ⟨⟨Q, eQ, hcQ, H, hQ, hsQ⟩, rfl⟩
end Bamler.MetricFlow
