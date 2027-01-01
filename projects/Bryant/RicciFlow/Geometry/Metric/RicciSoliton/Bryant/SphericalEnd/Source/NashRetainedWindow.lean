/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealization
import RicciFlow.Bamler.MetricFlow.PointConvergenceSubsequence

/-! # Choosing a genuine retained earlier time for recentered moving poles

Bamler II's timewise extraction and positivity of interval measure let one choose
an almost-everywhere good time in a prescribed past window, then remove finitely
many initial approximations to retain the same time on every slice. -/
open Set Filter MeasureTheory Topology Bamler
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence Bamler.MetricFlow.SmoothConvergence
open Bamler.MetricFlowPair
open scoped ENNReal NNReal
noncomputable section
universe u v
namespace BryantBlueprint
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {U J : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (P o).flow) U} {H : ℝ≥0}

/-- Every subsequence retains some good time in the requested finite window on a
further subsequence. Every retained pole time lies at least the prescribed gap later.
The original correspondence and indices are preserved. -/
theorem exists_retained_subsequence_in_past_window (hS : Setting P C J H)
    {t : ℕ → ℝ} {T : ℝ} (ht : Tendsto t atTop (𝓝 T)) {lo hi d : ℝ} (hwin : lo < hi)
    (hgap : hi + d ≤ T) (hdomain : Ioo lo hi ⊆ I none)
    {Good : ℝ → Prop} (hgood : ∀ᵐ s ∂volume.restrict (Ioo lo hi), Good s)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ s ∈ Ioo lo hi, Good s ∧
      Setting (fun o => P (o.map (φ ∘ κ))) (C.reindex (Option.map (φ ∘ κ))) (J ∪ {s}) H ∧
      (∀ o : Option ℕ, s ∈ C.times (o.map (φ ∘ κ))) ∧ ∀ i, s + d < t (φ (κ i)) := by
  obtain ⟨σ,hσ,E,hE,hset⟩ := hS.exists_timewise hφ
  have hm : volume (Ioo lo hi) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hwin)).ne'
  have hne : ∀ᵐ s ∂volume.restrict (Ioo lo hi), s ∉ E :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hE)
  obtain ⟨s,hs,hG,hsE⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hm (hgood.and hne)
  have htime := hset s ⟨hdomain hs,hsE⟩ id strictMono_id
  have hcom := (htime.converges s s (by
    rw [Icc_self]; exact singleton_subset_iff.mpr (hdomain hs))).2.1
  have hfollow := (ht.comp (hφ.comp hσ).tendsto_atTop).eventually_const_lt
    (show s + d < T by linarith only [hs.2,hgap])
  have hall : ∀ᶠ n in atTop, (s ∈ C.commonTimes (some (φ (σ n))) none) ∧
      s + d < t (φ (σ n)) := by
    filter_upwards [hcom,hfollow] with n hn ht'
    exact ⟨hn.2 ⟨mem_union_right J rfl,left_mem_Icc.mpr le_rfl⟩,ht'⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hall
  let ρ (i : ℕ) := N+i
  have hρ : StrictMono ρ := fun i j h => Nat.add_lt_add_left h N
  refine ⟨σ ∘ ρ,hσ.comp hρ,s,hs,hG,hset s ⟨hdomain hs,hsE⟩ ρ hρ,?_,?_⟩
  · intro o
    cases o with
    | none => exact (hN N le_rfl).1.2
    | some i => exact (hN (ρ i) (Nat.le_add_right N i)).1.1
  · intro i
    exact (hN (ρ i) (Nat.le_add_right N i)).2

end BryantBlueprint
