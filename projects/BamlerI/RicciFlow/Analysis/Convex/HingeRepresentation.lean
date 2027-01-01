/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.Finset.Max

/-!
# Positive hinge representation of finite supporting envelopes

Canonical right-derivative supports and a constructive finite-envelope theorem.
No hinge representation is assumed. Parallel supporting lines are handled.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped Topology

namespace ConvexOn

/-- A finite real convex function has its canonical right derivative as a supporting slope. -/
theorem rightDeriv_support_univ {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (z x : ℝ) :
    f z + derivWithin f (Ioi z) z * (x - z) ≤ f x := by
  have hz : z ∈ interior (univ : Set ℝ) := by simp
  rcases lt_trichotomy x z with hx | rfl | hx
  · have h := hf.slope_le_leftDeriv (mem_univ x) (mem_univ z) hx
      (hf.differentiableWithinAt_Iio_of_mem_interior hz)
    have hr := hf.leftDeriv_le_rightDeriv_of_mem_interior hz
    rw [slope_def_field] at h
    have hh := (div_le_iff₀ (sub_pos.mpr hx)).mp (h.trans hr)
    nlinarith
  · simp
  · have h := hf.le_slope_of_hasDerivWithinAt_Ioi (mem_univ z) (mem_univ x) hx
      (hf.hasDerivWithinAt_rightDeriv_of_mem_interior hz)
    rw [slope_def_field] at h
    have hh := (le_div_iff₀ (sub_pos.mpr hx)).mp h
    nlinarith

end ConvexOn

namespace Real

private theorem supporting_slopes_mono {f a b : ℝ → ℝ}
    (hle : ∀ z x, a z * x + b z ≤ f x) (htouch : ∀ z, a z * z + b z = f z)
    {x y : ℝ} (hxy : x ≤ y) : a x ≤ a y ∨ x = y := by
  rcases hxy.eq_or_lt with rfl | hxy
  · exact Or.inr rfl
  left
  have hx := hle x y
  have hy := hle y x
  rw [← htouch x] at hy
  rw [← htouch y] at hx
  nlinarith

/-- Finite envelopes of touching affine minorants are affine plus positive weighted hinges. -/
theorem exists_positive_hinge_representation
    {f a b : ℝ → ℝ} (hle : ∀ z x, a z * x + b z ≤ f x)
    (htouch : ∀ z, a z * z + b z = f z) (s : Finset ℝ) (hs : s.Nonempty) :
    ∃ α β : ℝ, ∃ terms : List (ℝ × ℝ),
      (∀ c ∈ terms, 0 ≤ c.1) ∧
      ∀ x, s.sup' hs (fun z => a z * x + b z) =
        α * x + β + (terms.map (fun c => c.1 * max (x - c.2) 0)).sum := by
  classical
  induction s using Finset.induction_on_max with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | insert y s hy ih =>
    by_cases hs0 : s = ∅
    · subst s
      refine ⟨a y,b y,[],by simp,?_⟩
      intro x
      simp
    have hsn : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs0
    obtain ⟨α,β,terms,hterms,hrep⟩ := ih hsn
    let z := s.max' hsn
    have hz : z ∈ s := s.max'_mem hsn
    have hzy : z < y := hy z hz
    have hsl : a z ≤ a y :=
      (supporting_slopes_mono hle htouch hzy.le).resolve_right hzy.ne
    have hFge (x : ℝ) : a z * x + b z ≤ s.sup' hsn (fun j => a j * x + b j) :=
      Finset.le_sup' (fun j => a j * x + b j) hz
    have htail (x : ℝ) (hx : z ≤ x) : s.sup' hsn (fun j => a j * x + b j) = a z * x + b z := by
      apply le_antisymm (Finset.sup'_le hsn _ ?_) (hFge x)
      intro j hj
      have hjz : j ≤ z := s.le_max' j hj
      have hsj : a j ≤ a z := by
        rcases supporting_slopes_mono hle htouch hjz with hh | rfl
        · exact hh
        · exact le_rfl
      have hjl := hle j z
      rw [← htouch z] at hjl
      nlinarith
    by_cases heq : a z = a y
    · have hb : b z = b y := by
        have h1 := hle z y
        have h2 := hle y z
        rw [← htouch y] at h1
        rw [← htouch z] at h2
        rw [heq] at h1 h2
        linarith
      refine ⟨α,β,terms,hterms,?_⟩
      intro x
      rw [Finset.sup'_insert hsn]
      change max (a y * x + b y) (s.sup' hsn (fun j => a j * x + b j)) = _
      rw [max_eq_right (by simpa only [heq,hb] using hFge x)]
      exact hrep x
    have hd : 0 < a y - a z := sub_pos.mpr (lt_of_le_of_ne hsl heq)
    let r := (b z - b y)/(a y - a z)
    have hr : (a y - a z) * r = b z - b y := mul_div_cancel₀ _ hd.ne'
    have hzr : z ≤ r := by
      have hh := hle y z
      rw [← htouch z] at hh
      apply (le_div_iff₀ hd).mpr
      nlinarith
    have hnew (x : ℝ) :
        max (a y * x + b y) (s.sup' hsn (fun j => a j * x + b j)) =
          s.sup' hsn (fun j => a j * x + b j) + (a y - a z) * max (x - r) 0 := by
      by_cases hx : x ≤ r
      · have hly : a y * x + b y ≤ a z * x + b z := by nlinarith
        rw [max_eq_right (hly.trans (hFge x)),max_eq_right (sub_nonpos.mpr hx),mul_zero,add_zero]
      · have hx' : r ≤ x := le_of_not_ge hx
        have hly : a z * x + b z ≤ a y * x + b y := by nlinarith
        rw [htail x (hzr.trans hx'),max_eq_left hly,max_eq_left (sub_nonneg.mpr hx')]
        nlinarith
    refine ⟨α,β,(a y - a z,r)::terms,?_,?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hd.le
      · exact hterms c hc
    · intro x
      rw [Finset.sup'_insert hsn]
      change max (a y * x + b y) (s.sup' hsn (fun j => a j * x + b j)) = _
      rw [hnew,hrep]
      simp only [List.map_cons,List.sum_cons]
      ring

end Real

namespace ConvexOn

/-- The canonical affine residual of a finite real convex function is nonnegative. -/
theorem residual_nonneg {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (x : ℝ) :
    0 ≤ f x - f 0 - derivWithin f (Ioi 0) 0 * x := by
  have h := hf.rightDeriv_support_univ 0 x
  simp only [sub_zero] at h
  linarith

end ConvexOn
