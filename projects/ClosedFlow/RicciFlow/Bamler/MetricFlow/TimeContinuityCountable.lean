/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.TimeContinuityWitness
/-! # Countably many discontinuities under full intrinsic support
The unrestricted printed Corollary 4.11 fails for instantaneous real collapse.
This theorem retains full intrinsic support at every time, but needs neither
a time interval nor nonempty slices. Actual point-source witnesses and a
countable dense set of source times reduce it to fixed-flow countability.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
  Bamler
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Before an actual terminal point, full intrinsic support turns a single
point-source conjugate flow into a test outside its countable exceptional set. -/
theorem countable_not_isTimeContinuousAt_before
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (T : I) (x : F.Slice T)
    (hsupport : ∀ s : I, s < T → F.sliceSupport s = univ) :
    {s : I | s < T ∧ ¬ F.IsTimeContinuousAt s}.Countable := by
  let J := I ∩ Iic (T : ℝ)
  let μ := F.conjugateHeatKernel T x
  have hfin := F.conjugateHeatKernel_variance_ne_top hF T x
  have hcount := μ.countable_not_continuousAt_metricMeanDistance
    (F.restrict inter_subset_left) (hF.restrict F inter_subset_left) μ hfin
  apply (hcount.image (Set.inclusion (show J ⊆ I from inter_subset_left))).mono
  intro s hs
  let sJ : J := ⟨s, s.property, hs.1.le⟩
  refine ⟨sJ, ?_, rfl⟩
  intro hc
  apply hs.2
  have hε : 0 < (T : ℝ) - s := sub_pos.mpr hs.1
  apply F.isTimeContinuousAt_of_local_fullSupport_conjugateHeatFlow hF s
    (show J ⊆ I from inter_subset_left) sJ.property hε _ μ hfin
    ((F.conjugateHeatKernel_support T x sJ hs.1).trans (hsupport s hs.1)) hc
  intro r hr
  refine ⟨hr.1, ?_⟩
  have hh := hr.2.2
  change r ≤ (T : ℝ)
  linarith
end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- A full-support concentrated metric flow with nonempty slices has at most
countably many failures of the exact universal time-continuity condition. -/
theorem countable_not_isTimeContinuousAt_of_fullSupport_nonempty
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (hsupport : ∀ t : I, F.sliceSupport t = univ)
    (hne : ∀ t : I, Nonempty (F.Slice t)) :
    {t : I | ¬ F.IsTimeContinuousAt t}.Countable := by
  obtain ⟨D, hDcount, hDdense⟩ := exists_countable_dense I
  let E : I → Set I := fun T => {s | s < T ∧ ¬ F.IsTimeContinuousAt s}
  have hE : ∀ T : I, (E T).Countable := by
    intro T
    obtain ⟨x⟩ := hne T
    exact F.countable_not_isTimeContinuousAt_before hF T x (fun s _ => hsupport s)
  let M : Set I := {s | ∀ T : I, T ≤ s}
  have hM : M.Countable := (show M.Subsingleton from fun a ha b hb =>
    le_antisymm (hb a) (ha b)).countable
  apply (hM.union (hDcount.biUnion (fun T _ => hE T))).mono
  intro s hs
  by_cases hfuture : ∃ T : I, s < T
  · obtain ⟨T, hTs, hTD⟩ := hDdense.inter_open_nonempty (Ioi s) isOpen_Ioi hfuture
    right
    exact mem_iUnion.mpr ⟨T, mem_iUnion.mpr ⟨hTD, hTs, hs⟩⟩
  · left
    exact fun T => le_of_not_gt (fun h => hfuture ⟨T, h⟩)
end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Full intrinsic support at every time gives countably many discontinuities.
Empty slices are allowed: any tested conjugate heat flow avoids them. -/
theorem countable_not_isTimeContinuousAt_of_fullSupport
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (hsupport : ∀ t : I, F.sliceSupport t = univ) :
    {t : I | ¬ F.IsTimeContinuousAt t}.Countable := by
  let J : Set ℝ := {t | ∃ ht : t ∈ I, Nonempty (F.Slice ⟨t, ht⟩)}
  have hJI : J ⊆ I := fun _ ht => ht.choose
  let G := F.restrict hJI
  have hne : ∀ t : J, Nonempty (G.Slice t) := by
    intro t
    obtain ⟨ht, hn⟩ := t.property
    exact hn
  have hfull : ∀ t : J, G.sliceSupport t = univ := by
    intro t
    apply eq_univ_of_forall
    intro x
    have hx : x ∈ F.sliceSupport ⟨t, hJI t.property⟩ := by
      rw [hsupport]
      trivial
    simp only [sliceSupport, mem_iInter]
    intro T hT y
    rw [F.sliceSupport_eq_kernel_support ⟨t, hJI t.property⟩
      ⟨T, hJI T.property⟩ hT y] at hx
    exact hx
  have hcount := G.countable_not_isTimeContinuousAt_of_fullSupport_nonempty
    (hF.restrict F hJI) hfull hne
  apply (hcount.image (Set.inclusion hJI)).mono
  intro s hs
  have hsne : Nonempty (F.Slice s) := by
    by_contra h
    apply hs
    intro K hKI h₀ μ _
    exact (h (μ.probability ⟨s, h₀⟩).nonempty).elim
  let sJ : J := ⟨s, s.property, hsne⟩
  refine ⟨sJ, ?_, rfl⟩
  intro hc
  apply hs
  intro K hKI h₀ μ hfin
  have hKJ : K ⊆ J := fun t ht => ⟨hKI ht, (μ.probability ⟨t, ht⟩).nonempty⟩
  exact hc K hKJ h₀ μ hfin
end Bamler.MetricFlow
