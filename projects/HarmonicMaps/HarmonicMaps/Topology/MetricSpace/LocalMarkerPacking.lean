/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Normed.FiniteParentPacking

/-!
# Packing tests charged to actual local marker sets

Local packing and total node content are explicit geometric
inputs. An actual nearby marker is retained for every charge. The engine
constructs the charging fibers; it does not construct a harmonic refinement
or assume its final packing conclusion. Node and test indices are arbitrary.
-/

section

open Set Metric
open scoped ENNReal
noncomputable section
namespace Metric

universe u

/-- Tests assigned to active nodes larger than their scaled radii are bounded
by the sum of actual node contents. The twice-inflated tests meet the local markers in their
half-balls and lie in the fourfold node windows. -/
theorem tsum_pow_le_of_tests_charged_to_local_markers
    {E V : Type*} {I : Type u} [PseudoMetricSpace E]
    (c : V → E) (r : V → ℝ) (Q : V → Set E) (k : ℕ) (C : ℝ≥0∞)
    (hlocal : ∀ v, ∀ {J : Type u} (y : J → E) (s : J → ℝ),
      Pairwise (fun i j => Disjoint (ball (y i) (s i)) (ball (y j) (s j))) →
      (∀ i, ball (y i) (s i) ⊆ ball (c v) (4 * r v)) →
      (∀ i, (ball (y i) (s i / 2) ∩ Q v).Nonempty) →
      ∑' i, ENNReal.ofReal (s i) ^ k ≤ C * ENNReal.ofReal (r v) ^ k)
    {L : ℝ} (hL : 1 ≤ L) (p : I → V) (x : I → E) (t : I → ℝ)
    (ht : ∀ i, 0 < t i)
    (hdisj : Pairwise (fun i j =>
      Disjoint (ball (x i) (4 * L * t i)) (ball (x j) (4 * L * t j))))
    (hx : ∀ i, x i ∈ ball (c (p i)) (r (p i)))
    (hsize : ∀ i, L * t i < r (p i))
    (hnear : ∀ i, ∃ q ∈ Q (p i), dist (x i) q < L * t i) :
    ∑' i, ENNReal.ofReal (t i) ^ k ≤ C * ∑' v, ENNReal.ofReal (r v) ^ k := by
  classical
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hfiber (v : V) :
      (∑' i : p ⁻¹' {v}, ENNReal.ofReal (t i) ^ k) ≤ C * ENNReal.ofReal (r v) ^ k := by
    have hp (i : p ⁻¹' {v}) : p i = v := i.property
    have hcontained (i : p ⁻¹' {v}) :
        ball (x i) (2 * L * t i) ⊆ ball (c v) (4 * r v) := by
      have hi : dist (x i) (c v) < r v := by simpa only [hp i, mem_ball] using hx i
      have hs : L * t i < r v := by simpa only [hp i] using hsize i
      have hr : 0 < r v := (mul_pos hLpos (ht i)).trans hs
      intro z hz
      have hz' : dist z (x i) < 2 * L * t i := hz
      change dist z (c v) < 4 * r v
      have htri := dist_triangle z (x i) (c v)
      linarith only [hi, hs, hr, hz', htri]
    have hmeet (i : p ⁻¹' {v}) :
        (ball (x i) ((2 * L * t i) / 2) ∩ Q v).Nonempty := by
      obtain ⟨q, hq, hqx⟩ := hnear i
      refine ⟨q, ?_, ?_⟩
      · change dist q (x i) < (2 * L * t i) / 2
        rw [dist_comm]
        linarith only [hqx]
      · simpa only [hp i] using hq
    have hsmallDisjoint : Pairwise (fun i j : p ⁻¹' {v} =>
        Disjoint (ball (x i) (2 * L * t i)) (ball (x j) (2 * L * t j))) := by
      intro i j hij
      apply (hdisj (fun he => hij (Subtype.ext he))).mono
      · apply ball_subset_ball
        have hh := mul_pos hLpos (ht i)
        nlinarith only [hh]
      · apply ball_subset_ball
        have hh := mul_pos hLpos (ht j)
        nlinarith only [hh]
    calc
      _ ≤ ∑' i : p ⁻¹' {v}, ENNReal.ofReal (2 * L * t i) ^ k := by
        apply ENNReal.tsum_le_tsum
        intro i
        apply pow_le_pow_left' (ENNReal.ofReal_le_ofReal ?_) k
        have hh := mul_le_mul_of_nonneg_right hL (ht i).le
        nlinarith only [hh, ht i]
      _ ≤ _ := hlocal v (fun i : p ⁻¹' {v} => x i) (fun i => 2 * L * t i)
        hsmallDisjoint hcontained hmeet
  calc
    _ = ∑' v, ∑' i : p ⁻¹' {v}, ENNReal.ofReal (t i) ^ k :=
      (ENNReal.tsum_fiberwise (fun i => ENNReal.ofReal (t i) ^ k) p).symm
    _ ≤ ∑' v, C * ENNReal.ofReal (r v) ^ k := ENNReal.tsum_le_tsum hfiber
    _ = _ := ENNReal.tsum_mul_left

/-- A local marker charge for each small test, together with bounded total
node content, gives global packing. The large tests contribute at most one:
their centers lie in the unit ball, their inflated balls are disjoint, and
their original radii are at most one. No countability premise is necessary. -/
theorem tsum_pow_le_one_add_of_local_marker_charges
    {E V : Type*} {I : Type u} [PseudoMetricSpace E]
    (c : V → E) (r : V → ℝ) (Q : V → Set E) (k : ℕ) (C B : ℝ≥0∞)
    (hcontent : (∑' v, ENNReal.ofReal (r v) ^ k) ≤ B)
    (hlocal : ∀ v, ∀ {J : Type u} (y : J → E) (s : J → ℝ),
      Pairwise (fun i j => Disjoint (ball (y i) (s i)) (ball (y j) (s j))) →
      (∀ i, ball (y i) (s i) ⊆ ball (c v) (4 * r v)) →
      (∀ i, (ball (y i) (s i / 2) ∩ Q v).Nonempty) →
      ∑' i, ENNReal.ofReal (s i) ^ k ≤ C * ENNReal.ofReal (r v) ^ k)
    (o : E) {L : ℝ} (hL : 1 ≤ L) (x : I → E) (t : I → ℝ)
    (hx : ∀ i, x i ∈ ball o 1) (ht : ∀ i, 0 < t i) (htcap : ∀ i, t i ≤ 1)
    (hdisj : Pairwise (fun i j =>
      Disjoint (ball (x i) (4 * L * t i)) (ball (x j) (4 * L * t j))))
    (hcharge : ∀ i, L * t i < 1 → ∃ v,
      x i ∈ ball (c v) (r v) ∧ L * t i < r v ∧
        ∃ q ∈ Q v, dist (x i) q < L * t i) :
    ∑' i, ENNReal.ofReal (t i) ^ k ≤ 1 + C * B := by
  classical
  let small : Set I := {i | L * t i < 1}
  have hcharged (i : small) : ∃ v,
      x i ∈ ball (c v) (r v) ∧ L * t i < r v ∧
        ∃ q ∈ Q v, dist (x i) q < L * t i := hcharge i i.property
  choose p hp using hcharged
  have hsmall : (∑' i : small, ENNReal.ofReal (t i) ^ k) ≤ C * B := by
    have hh := tsum_pow_le_of_tests_charged_to_local_markers c r Q k C hlocal hL
      p (fun i : small => x i) (fun i => t i) (fun i => ht i)
      (fun i j hij => hdisj (fun he => hij (Subtype.ext he)))
      (fun i => (hp i).1) (fun i => (hp i).2.1) (fun i => (hp i).2.2)
    exact hh.trans (mul_le_mul' le_rfl hcontent)
  have hlarge : (∑' i : ↥(smallᶜ), ENNReal.ofReal (t i) ^ k) ≤ 1 := by
    have hcontains (i : ↥(smallᶜ)) : o ∈ ball (x i) (4 * L * t i) := by
      have hs : 1 ≤ L * t i := le_of_not_gt i.property
      have hi : dist (x i) o < 1 := hx i
      change dist o (x i) < 4 * L * t i
      rw [dist_comm]
      linarith only [hi, hs]
    have heq (i j : ↥(smallᶜ)) : i = j := by
      by_contra hij
      exact Set.disjoint_left.mp (hdisj (fun he => hij (Subtype.ext he)))
        (hcontains i) (hcontains j)
    by_cases hne : Nonempty ↥(smallᶜ)
    · let i₀ : ↥(smallᶜ) := Classical.choice hne
      rw [tsum_eq_single i₀ (fun i hi => (hi (heq i i₀)).elim)]
      have hh := pow_le_pow_left' (ENNReal.ofReal_le_ofReal (htcap i₀)) k
      simpa only [ENNReal.ofReal_one, one_pow] using hh
    · let : IsEmpty ↥(smallᶜ) := ⟨fun i => hne ⟨i⟩⟩
      simp
  have hsplit :
      (∑' i : small, ENNReal.ofReal (t i) ^ k) +
        (∑' i : ↥(smallᶜ), ENNReal.ofReal (t i) ^ k) =
          ∑' i, ENNReal.ofReal (t i) ^ k :=
    ENNReal.summable.tsum_add_tsum_compl
      (f := fun i => ENNReal.ofReal (t i) ^ k) ENNReal.summable
  calc
    _ = (∑' i : ↥(smallᶜ), ENNReal.ofReal (t i) ^ k) +
        (∑' i : small, ENNReal.ofReal (t i) ^ k) := by rw [← hsplit, add_comm]
    _ ≤ _ := add_le_add hlarge hsmall

end Metric
end

end
