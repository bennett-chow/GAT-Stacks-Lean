/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Monotone

/-! # Exhaustion by a function increasing along a complete flow

Suppose a function increases at a uniform positive rate off a compact set,
while a positive function vanishing at infinity is nonincreasing there.
Every backward orbit reaches the compact set. Its last visit gives a uniform
bound for the time needed to reach any given sublevel by the forward flow.
-/

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

private theorem orbit_increment {u : ℝ → ℝ} {c t : ℝ} (ht : t ≤ 0) (hu : Continuous u)
    (h : ∀ s ∈ Ioo t 0, ∃ v, c ≤ v ∧ HasDerivAt u v s) :
    c * (0 - t) ≤ u 0 - u t := by
  rcases ht.lt_or_eq with ht | rfl
  · obtain ⟨s, hs, he⟩ := exists_deriv_eq_slope u ht hu.continuousOn
      (fun s hs => (h s hs).choose_spec.2.differentiableAt.differentiableWithinAt)
    obtain ⟨v, hv, hd⟩ := h s hs
    rw [← hd.deriv, he] at hv
    exact (le_div_iff₀ (sub_pos.mpr ht)).mp hv
  · simp

/-- For a continuous complete flow, an increasing potential and a positive
function vanishing at infinity give compact control of every potential sublevel.
The estimates are needed only off one compact set. -/
theorem tendsto_potential_of_flow (X : Type*) [TopologicalSpace X] [T2Space X]
    (Φ : ℝ → X → X) (hc : Continuous (fun p : ℝ × X => Φ p.1 p.2))
    (hzero : ∀ x, Φ 0 x = x) (hadd : ∀ s t x, Φ (s + t) x = Φ t (Φ s x))
    (f q : X → ℝ) (hf : Continuous f) (hq : Continuous q)
    (hqpos : ∀ x, 0 < q x) (hlim : Tendsto q (cocompact X) (𝓝 0))
    {K : Set X} (hK : IsCompact K) {c : ℝ} (hpos : 0 < c)
    (hd : ∀ x s, Φ s x ∉ K →
      (∃ v, c ≤ v ∧ HasDerivAt (fun t => f (Φ t x)) v s) ∧
      (∃ v, v ≤ 0 ∧ HasDerivAt (fun t => q (Φ t x)) v s)) :
    Tendsto f (cocompact X) atTop := by
  have hcurve (x : X) : Continuous (fun t => Φ t x) :=
    hc.comp (continuous_id.prodMk continuous_const)
  have hhit (x : X) : ∃ s ≤ 0, Φ s x ∈ K := by
    by_contra! hmiss
    obtain ⟨L, hL, hLq⟩ := mem_cocompact.mp (hlim.eventually_lt_const (hqpos x))
    obtain ⟨B, hB⟩ := hL.bddBelow_image hf.continuousOn
    have hLower (s : ℝ) (hs : s ≤ 0) : B ≤ f (Φ s x) := by
      apply hB
      apply mem_image_of_mem
      by_contra h
      have hsmall : q (Φ s x) < q x := hLq h
      have hmono := orbit_increment (u := fun t => -q (Φ t x)) (c := 0) hs
        (hq.comp (hcurve x)).neg (fun t ht => by
          obtain ⟨v, hv, hder⟩ := (hd x t (hmiss t ht.2.le)).2
          exact ⟨-v, neg_nonneg.mpr hv, hder.neg⟩)
      rw [hzero] at hmono
      linarith
    let s := min 0 ((B - f x - 1) / c)
    have hs : s ≤ 0 := min_le_left ..
    have hdiff := orbit_increment (u := fun t => f (Φ t x)) hs (hf.comp (hcurve x))
      (fun t ht => (hd x t (hmiss t ht.2.le)).1)
    rw [hzero] at hdiff
    have hsmall := (le_div_iff₀ hpos).mp (min_le_right 0 ((B - f x - 1) / c))
    change s * c ≤ _ at hsmall
    linarith [hLower s hs]
  obtain ⟨B, hB⟩ := hK.bddBelow_image hf.continuousOn
  apply tendsto_atTop.mpr
  intro A
  let T := max ((A - B) / c) 0
  let D := (fun p : ℝ × X => Φ p.1 p.2) '' (Icc 0 T ×ˢ K)
  have hD : IsCompact D := (isCompact_Icc.prod hK).image hc
  filter_upwards [hD.compl_mem_cocompact] with x hx
  by_contra! hsmall
  let S := Iic (0 : ℝ) ∩ (fun s => Φ s x) ⁻¹' K
  have hclosed : IsClosed S := isClosed_Iic.inter (hK.isClosed.preimage (hcurve x))
  have hne : S.Nonempty := by
    obtain ⟨s, hs, hk⟩ := hhit x
    exact ⟨s, hs, hk⟩
  have hbdd : BddAbove S := ⟨0, fun _ hs => hs.1⟩
  let s := sSup S
  have hm : IsGreatest S s := hclosed.isGreatest_csSup hne hbdd
  have hdiff := orbit_increment (u := fun t => f (Φ t x)) hm.1.1 (hf.comp (hcurve x))
    (fun t ht => (hd x t fun htK => ht.1.not_ge (hm.2 ⟨ht.2.le, htK⟩)).1)
  rw [hzero] at hdiff
  have hB' := hB (mem_image_of_mem f hm.1.2)
  have htime : -s ≤ T := le_trans ((le_div_iff₀ hpos).mpr (by linarith)) (le_max_left ..)
  apply hx
  refine ⟨(-s, Φ s x), ⟨⟨neg_nonneg.mpr hm.1.1, htime⟩, hm.1.2⟩, ?_⟩
  change Φ (-s) (Φ s x) = x
  rw [← hadd, add_neg_cancel, hzero]

end DifferentialGeometry.Analysis
