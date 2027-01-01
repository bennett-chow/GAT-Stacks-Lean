/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowBridgeLimitChildren
import RicciFlow.Bamler.MetricFlow.FutureCompletionOldContinuity
import RicciFlow.Bamler.MetricFlow.TimeContinuityLocal

/-! # The one-point extension keeps future continuity

Bamler II, arXiv:2003.07708v2, Remark 5.9 (one-point extension) and Definition 4.25 (future
continuity); used for the extension `𝒳_0 = {x_max}` of Bamler III, l.647–648.

Proved here:

* `singletonExtensionFutureContinuous`: the child `SingletonExtensionFutureContinuousStatement`
  of `RowBridgeLimitChildren.lean`. At the added time `a` the future is a point
  (`isFutureContinuousAt_of_greatest`). At an old time `t₀ < a`, `(-∞, a)` is a neighbourhood
  of `t₀`, so time continuity of the future of `t₀` is local
  (`IsTimeContinuousAt.of_restrict_of_mem_nhds`) and transfers through the isometry of the
  extension (`FlowIsometry.isTimeContinuousAt_iff`).
* `rowBridgeLimit_of_varianceConvergence`: `RowBridgeLimitStatement` over the two remaining
  children `RowBridgeLimitVarianceStatement` and `RowBridgeLimitConvergenceStatement`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow

namespace RicciFlow.Bamler.Structure

/-- **The one-point extension keeps future continuity.** -/
theorem singletonExtensionFutureContinuous : SingletonExtensionFutureContinuousStatement := by
  intro I₀ I Q P hI₀ a hlt hP _ hφ hQ t₀
  obtain ⟨φ, hφ⟩ := hφ
  have hQφ : ∀ t ∈ Q.times, t ∈ φ.times := fun t ht => by
    rw [hφ]
    exact ht
  have hQP : ∀ t ∈ Q.times, t ∈ P.times := fun t ht => by
    rw [hP]
    exact Or.inr ht
  have hle : ∀ s ∈ P.times, s ≤ a := fun s hs => by
    rw [hP] at hs
    rcases hs with rfl | h
    · exact le_rfl
    · exact (hlt s h).le
  by_cases h : (t₀ : ℝ) = a
  · exact isFutureContinuousAt_of_greatest P.flow t₀ fun s =>
      show (s : ℝ) ≤ t₀ from (hle s s.2).trans h.ge
  have ht₀ : (t₀ : ℝ) ∈ Q.times := by
    have h1 : (t₀ : ℝ) ∈ insert a Q.times := by
      rw [← hP]
      exact t₀.2
    exact h1.resolve_left h
  have hta : (t₀ : ℝ) < a := hlt _ ht₀
  let J : Set ℝ := Q.times ∩ Ici (t₀ : ℝ)
  have hJ : J ⊆ P.times ∩ Ici (t₀ : ℝ) := fun t ht => ⟨hQP t ht.1, ht.2⟩
  have h₀ : (t₀ : ℝ) ∈ J := ⟨ht₀, mem_Ici.2 le_rfl⟩
  have hnear : {t : ↥(P.times ∩ Ici (t₀ : ℝ)) | (t : ℝ) ∈ J} ∈
      𝓝 (⟨t₀, t₀.2, mem_Ici.2 le_rfl⟩ : ↥(P.times ∩ Ici (t₀ : ℝ))) := by
    refine Filter.mem_of_superset
      (continuous_subtype_val.continuousAt.preimage_mem_nhds (Iio_mem_nhds hta)) ?_
    intro t ht
    have h1 : (t : ℝ) ∈ insert a Q.times := by
      rw [← hP]
      exact t.2.1
    exact ⟨h1.resolve_left (ne_of_lt ht), t.2.2⟩
  let ψ : FlowIsometry (Q.flow.restrict (fun _ ht => ht.1 : J ⊆ Q.times))
      ((P.flow.restrict (inter_subset_left : P.times ∩ Ici (t₀ : ℝ) ⊆ P.times)).restrict hJ) :=
    { slice := fun t => φ.iso.slice ⟨t, hQφ t t.2.1⟩
      map_kernel := fun s t hst x =>
        φ.iso.map_kernel ⟨s, hQφ s s.2.1⟩ ⟨t, hQφ t t.2.1⟩ hst x }
  exact IsTimeContinuousAt.of_restrict_of_mem_nhds _ hJ _ h₀ hnear
    ((ψ.isTimeContinuousAt_iff ⟨t₀, h₀⟩).1 (hQ ⟨t₀, ht₀⟩))

/-- **Child (b) of the row bridge over its two remaining children**: the variance bound and the
convergence of the slab pairs. -/
theorem rowBridgeLimit_of_varianceConvergence {n : ℕ} [NeZero n]
    (hvar : RowBridgeLimitVarianceStatement n) (hconv : RowBridgeLimitConvergenceStatement n) :
    RowBridgeLimitStatement n :=
  rowBridgeLimit_of_children hvar singletonExtensionFutureContinuous hconv

end RicciFlow.Bamler.Structure
