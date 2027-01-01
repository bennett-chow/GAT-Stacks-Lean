/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Compact-family terminal-window barrier continuation
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped Topology ENNReal

/-- A continuous compact family cannot cross a barrier when every closed terminal
window below the barrier improves to a strict bound at its initial time. -/
theorem ContinuousOn.lt_of_terminal_window_improvement
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {a b : ℝ} {R : ℝ≥0∞} {f : ℝ × X → ℝ≥0∞}
    (hf : ContinuousOn f (Icc a b ×ˢ univ))
    (hb : ∀ x, f (b, x) < R)
    (himprove : ∀ s ∈ Icc a b,
      (∀ t ∈ Icc s b, ∀ x, f (t, x) ≤ R) → ∀ x, f (s, x) < R) :
    ∀ t ∈ Icc a b, ∀ x, f (t, x) < R := by
  intro t ht x
  by_contra hn
  let T := Icc a b
  let : CompactSpace T := isCompact_iff_compactSpace.mp isCompact_Icc
  let F : T × X → ℝ≥0∞ := fun p => f (p.1, p.2)
  have hF : Continuous F := hf.comp_continuous
    (continuous_subtype_val.prodMap continuous_id) (fun p => ⟨p.1.2, mem_univ _⟩)
  let A : Set (T × X) := {p | R ≤ F p}
  have hA : IsClosed A := isClosed_le continuous_const hF
  have hAne : A.Nonempty := ⟨(⟨t, ht⟩, x), le_of_not_gt hn⟩
  obtain ⟨p, hp, hmax⟩ := hA.isCompact.exists_isMaxOn hAne
    (continuous_subtype_val.comp continuous_fst).continuousOn
  have hpb : (p.1 : ℝ) < b := by
    apply lt_of_le_of_ne p.1.2.2
    intro he
    have h := hb p.2
    rw [← he] at h
    exact (not_le_of_gt h) hp
  have hafter (s : ℝ) (hs : s ∈ Ioc (p.1 : ℝ) b) (y : X) : f (s, y) < R := by
    by_contra hn
    have hsT : s ∈ T := ⟨p.1.2.1.trans hs.1.le, hs.2⟩
    have hmem : (⟨s, hsT⟩, y) ∈ A := le_of_not_gt hn
    exact (not_le_of_gt hs.1) (hmax hmem)
  have hweak (s : ℝ) (hs : s ∈ Icc (p.1 : ℝ) b) (y : X) : f (s, y) ≤ R := by
    rcases hs.1.eq_or_lt with he | he
    · subst s
      have hc : ContinuousOn (fun s : ℝ => f (s, y)) (closure (Ioc (p.1 : ℝ) b)) := by
        rw [closure_Ioc hpb.ne]
        exact hf.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun s hs => ⟨⟨p.1.2.1.trans hs.1, hs.2⟩, mem_univ _⟩)
      have hm : MapsTo (fun s : ℝ => f (s, y)) (Ioc (p.1 : ℝ) b) (Iic R) :=
        fun s hs => (hafter s hs y).le
      have hcl : (p.1 : ℝ) ∈ closure (Ioc (p.1 : ℝ) b) := by
        rw [closure_Ioc hpb.ne]
        exact ⟨le_rfl, hpb.le⟩
      simpa only [closure_Iic, mem_Iic] using hm.closure_of_continuousOn hc hcl
    · exact (hafter s ⟨he, hs.2⟩ y).le
  exact (not_le_of_gt (himprove p.1 p.1.2 hweak p.2)) hp

/-- The forward form of compact-family barrier continuation: every initial
window below the barrier improves to a strict bound at its terminal time. -/
theorem ContinuousOn.lt_of_initial_window_improvement
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {a b : ℝ} {R : ℝ≥0∞} {f : ℝ × X → ℝ≥0∞}
    (hf : ContinuousOn f (Icc a b ×ˢ univ))
    (ha : ∀ x, f (a, x) < R)
    (himprove : ∀ s ∈ Icc a b,
      (∀ t ∈ Icc a s, ∀ x, f (t, x) ≤ R) → ∀ x, f (s, x) < R) :
    ∀ t ∈ Icc a b, ∀ x, f (t, x) < R := by
  have hc : ContinuousOn (fun p : ℝ × X => f (-p.1, p.2))
      (Icc (-b) (-a) ×ˢ univ) :=
    hf.comp (continuous_fst.neg.prodMk continuous_snd).continuousOn
      (fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, mem_univ _⟩)
  have hall := hc.lt_of_terminal_window_improvement
    (R := R) (fun x => by simpa only [neg_neg] using ha x) ?_
  · intro t ht x
    simpa only [neg_neg] using hall (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ x
  · intro s hs hweak x
    apply himprove (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    intro t ht y
    simpa only [neg_neg] using hweak (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ y
