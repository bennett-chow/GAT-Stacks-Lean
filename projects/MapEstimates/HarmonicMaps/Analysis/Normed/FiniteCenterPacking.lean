/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Topology.MetricSpace.PackingLimit
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Algebra.Order.Floor.Ring
/-!
# Finite-center packing bounds

A disjoint family meeting
one finite set cannot contain more members than that set has points. This does
not give a bound uniform in refinement depth for a changing center set.
-/

open Set
open scoped ENNReal
noncomputable section

namespace Finset

/-- Distinct disjoint sets meeting a fixed finite set select distinct points. -/
private theorem card_le_of_pairwiseDisjoint_meets_finset {E I : Type*}
    (F : Finset I) (S : Finset E) (U : I → Set E)
    (hdisj : (F : Set I).PairwiseDisjoint U)
    (hmeet : ∀ i ∈ F, ∃ x ∈ S, x ∈ U i) : F.card ≤ S.card := by
  classical
  have hx : ∀ i : F, ∃ x : S, (x : E) ∈ U (i : I) := by
    intro i
    obtain ⟨x, hxS, hxU⟩ := hmeet i i.property
    exact ⟨⟨x, hxS⟩, hxU⟩
  choose f hf using hx
  apply card_le_card_of_injective (f := f)
  intro i j hij
  apply Subtype.ext
  by_contra hne
  have hj : (f i : E) ∈ U (j : I) := by
    rw [hij]
    exact hf j
  exact Set.disjoint_left.mp (hdisj i.property j.property hne) (hf i) hj

end Finset

namespace Set

/-- Bounded nonnegative weights on a disjoint family meeting a finite set have
an ordinary finite-cardinality bound, even for an arbitrary index type. -/
private theorem tsum_le_card_mul_of_meets_finset {E I : Type*}
    (S : Finset E) (U : I → Set E) (hdisj : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hmeet : ∀ i, ∃ x ∈ S, x ∈ U i)
    (w : I → ℝ≥0∞) (C : ℝ≥0∞) (hw : ∀ i, w i ≤ C) :
    ∑' i, w i ≤ S.card * C := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  have hcard : F.card ≤ S.card :=
    F.card_le_of_pairwiseDisjoint_meets_finset S U
      (fun _ _ _ _ hne => hdisj hne) (fun i _ => hmeet i)
  calc
    (∑ i ∈ F, w i) ≤ ∑ _i ∈ F, C := Finset.sum_le_sum fun i _ => hw i
    _ = (F.card : ℝ≥0∞) * C := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ S.card * C := mul_le_mul_left (by exact_mod_cast hcard) C

end Set

namespace Metric

/-- Disjoint balls contained in one bounded ball and meeting a finite center
set have a packing bound from that set's cardinality. The half-ball condition
is retained for the intended covering application. -/
theorem tsum_pow_le_card_mul_of_disjoint_ball_meets_finset
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (S : Finset E) (x : I → E) (r : I → ℝ) (o : E) {R : ℝ} (hR : 0 ≤ R)
    (hdisj : Pairwise (fun i j => Disjoint (ball (x i) (r i)) (ball (x j) (r j))))
    (hmeet : ∀ i, (ball (x i) (r i / 2) ∩ (S : Set E)).Nonempty)
    (hsub : ∀ i, ball (x i) (r i) ⊆ ball o R) (k : ℕ) :
    ∑' i, ENNReal.ofReal (r i) ^ k ≤ S.card * ENNReal.ofReal R ^ k := by
  have hr (i : I) : 0 < r i := by
    obtain ⟨p, hp, _⟩ := hmeet i
    change dist p (x i) < r i / 2 at hp
    linarith only [dist_nonneg (x := p) (y := x i), hp]
  have hbound (i : I) : r i ≤ R := by
    have hd := diam_mono (hsub i) isBounded_ball
    rw [diam_ball_eq (x i) (hr i).le, diam_ball_eq o hR] at hd
    linarith only [hd]
  apply Set.tsum_le_card_mul_of_meets_finset S (fun i => ball (x i) (r i)) hdisj
  · intro i
    obtain ⟨p, hp, hpS⟩ := hmeet i
    exact ⟨p, hpS, ball_subset_ball (by linarith only [hr i]) hp⟩
  · intro i
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hbound i)) k

end Metric

/-!
# Finite marker inventory from local equal-radius content

Scalar content estimate. The local E/F contents, at a genuine positive common
relative radius, imply a uniform finite inventory bound before the map. No
terminal packing inequality is an input.
-/

open scoped BigOperators
noncomputable section
namespace Finset

/-- Equal-radius local E/F content bounds give a rank-uniform finite inventory
bound, including overlap of E and F and rank zero. -/
theorem card_union_le_ceil_of_equal_radius_content
    {X : Type*} [DecidableEq X] (E F : Finset X) {k d : ℕ} (hk : k ≤ d)
    {α s C η : ℝ} (hα : 0 < α) (hαcap : α ≤ 1) (hs : 0 < s)
    (hE : ∑ _x ∈ E, (α * s) ^ k ≤ C * s ^ k)
    (hF : ∑ _x ∈ F, (α * s) ^ k ≤ η * s ^ k) :
    (E ∪ F).card ≤ ⌈(C + η) / α ^ d⌉₊ := by
  have hE' : (E.card : ℝ) * (α * s) ^ k ≤ C * s ^ k := by
    simpa only [sum_const, nsmul_eq_mul] using hE
  have hF' : (F.card : ℝ) * (α * s) ^ k ≤ η * s ^ k := by
    simpa only [sum_const, nsmul_eq_mul] using hF
  have hcard : ((E ∪ F).card : ℝ) ≤ (E.card : ℝ) + F.card := by
    exact_mod_cast card_union_le E F
  have hcontent : ((E ∪ F).card : ℝ) * (α * s) ^ k ≤ (C + η) * s ^ k := by
    calc
      _ ≤ ((E.card : ℝ) + F.card) * (α * s) ^ k :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ _ := by nlinarith only [hE', hF']
  have hraw : ((E ∪ F).card : ℝ) * α ^ k ≤ C + η := by
    apply (mul_le_mul_iff_left₀ (pow_pos hs k)).mp
    simpa only [mul_pow, mul_assoc] using hcontent
  have hpow : α ^ d ≤ α ^ k := pow_le_pow_of_le_one hα.le hαcap hk
  have hquot : ((E ∪ F).card : ℝ) ≤ (C + η) / α ^ d := by
    apply (le_div_iff₀ (pow_pos hα d)).mpr
    exact (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)).trans hraw
  exact_mod_cast hquot.trans (Nat.le_ceil ((C + η) / α ^ d))

end Finset
end
