/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Tactic.Linarith

/-! Multiplicative approximate minima and coverings from positive-scale descent. -/

noncomputable section
open Set
namespace Set

/-- A nonempty set of real scales bounded away from zero admits a
multiplicative approximate minimizer. No minimum or compactness is assumed. -/
theorem exists_multiplicative_approximate_minimizer
    {S : Set ℝ} (hS : S.Nonempty) {ℓ q : ℝ} (hℓ : 0 < ℓ)
    (hfloor : ∀ s ∈ S, ℓ ≤ s) (hq : 0 < q) (hq1 : q < 1) :
    ∃ s ∈ S, ∀ t ∈ S, q * s < t := by
  have hb : BddBelow S := ⟨ℓ, hfloor⟩
  have hm : 0 < sInf S := hℓ.trans_le (le_csInf hS hfloor)
  have hgap : sInf S < sInf S / q := (lt_div_iff₀ hq).mpr (by nlinarith)
  obtain ⟨s, hs, hslt⟩ := exists_lt_of_csInf_lt hS hgap
  refine ⟨s, hs, fun t ht => ?_⟩
  have hqs : q * s < sInf S := by
    have hh := (lt_div_iff₀ hq).mp hslt
    nlinarith only [hh]
  exact hqs.trans_le (csInf_le hb ht)

/-- Uniform multiplicative descent is impossible for a nonempty family of
scales with a positive floor. This replaces an unjustified attained minimum. -/
theorem eq_empty_of_scale_contraction
    {S : Set ℝ} {ℓ q : ℝ} (hℓ : 0 < ℓ) (hfloor : ∀ s ∈ S, ℓ ≤ s)
    (hq : 0 < q) (hq1 : q < 1)
    (hstep : ∀ s ∈ S, ∃ t ∈ S, t ≤ q * s) : S = ∅ := by
  by_contra hne
  obtain ⟨s, hs, hmin⟩ := exists_multiplicative_approximate_minimizer
    (nonempty_iff_ne_empty.mpr hne) hℓ hfloor hq hq1
  obtain ⟨t, ht, hts⟩ := hstep s hs
  exact (not_le_of_gt (hmin t ht)) hts


/-- A covering follows from coarse entry and uniform scale contraction for
uncovered points, provided every admissible scale stays above a positive floor.
This criterion requires the geometric descent step; it does not assume a minimum. -/
theorem subset_iUnion_of_scale_contraction {X ι : Type*}
    (A : ι → ℝ → Set X) (ρ : ι → ℝ) {K : Set X} {ℓ R q : ℝ}
    (hℓ : 0 < ℓ) (hfloor : ∀ i, ℓ ≤ ρ i) (hq : 0 < q) (hq1 : q < 1)
    (hentry : ∀ w ∈ K, ∃ i r, ρ i ≤ r ∧ r ≤ R ∧ w ∈ A i r)
    (hstep : ∀ w ∈ K, (∀ i, w ∉ A i (ρ i)) →
      ∀ i r, ρ i ≤ r → r ≤ R → w ∈ A i r →
        ∃ j s, ρ j ≤ s ∧ s ≤ R ∧ w ∈ A j s ∧ s ≤ q * r) :
    K ⊆ ⋃ i, A i (ρ i) := by
  intro w hw
  by_contra hn
  have hnot : ∀ i, w ∉ A i (ρ i) := fun i hi => hn (mem_iUnion.mpr ⟨i, hi⟩)
  let S : Set ℝ := {r | ∃ i, ρ i ≤ r ∧ r ≤ R ∧ w ∈ A i r}
  have hS : S.Nonempty := by
    obtain ⟨i, r, hρr, hrR, hwr⟩ := hentry w hw
    exact ⟨r, i, hρr, hrR, hwr⟩
  have hSf : ∀ r ∈ S, ℓ ≤ r := by
    rintro r ⟨i, hρr, _, _⟩
    exact (hfloor i).trans hρr
  have hSs : ∀ r ∈ S, ∃ s ∈ S, s ≤ q * r := by
    rintro r ⟨i, hρr, hrR, hwr⟩
    obtain ⟨j, s, hρs, hsR, hws, hsr⟩ := hstep w hw hnot i r hρr hrR hwr
    exact ⟨s, ⟨j, hρs, hsR, hws⟩, hsr⟩
  exact hS.ne_empty (eq_empty_of_scale_contraction hℓ hSf hq hq1 hSs)

end Set
