/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/

import HarmonicMaps.QuantitativeStratification.HighEnergyBandCover
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import HarmonicMaps.QuantitativeStratification.FirstScaleAnnular
import HarmonicMaps.QuantitativeStratification.AnnularTerminalSelection
import HarmonicMaps.Analysis.Normed.FiniteCenterPacking
/-!
# Finite terminal inventories and their total contents

The finite-inventory cardinality bound is supplied by FiniteCenterPacking.
Each parent is assigned actual b/e/f centers from its given analytic alternative.
The sum bounds use separate high and low parent contents; no marker packing is
assumed. The local exceptional tolerance can therefore be chosen using only the
high-parent bound, before the low-radius parameter is selected.
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section

private theorem terminal_inventory_ofReal_sum_le
    {X : Type*} (Q : Finset X) {r s C : ℝ} {k : ℕ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hC : 0 ≤ C)
    (h : ∑ _z ∈ Q, r ^ k ≤ C * s ^ k) :
    (∑ _z ∈ Q, ENNReal.ofReal r ^ k) ≤
      ENNReal.ofReal C * ENNReal.ofReal s ^ k := by
  calc
    _ = ENNReal.ofReal (∑ _z ∈ Q, r ^ k) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => pow_nonneg hr k)]
      simp only [ENNReal.ofReal_pow hr]
    _ ≤ ENNReal.ofReal (C * s ^ k) := ENNReal.ofReal_le_ofReal h
    _ = _ := by rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_pow hs]

private theorem terminal_inventory_tsum_le_of_classes
    {P : Type*} (Low : Set P) (f g : P → ℝ≥0∞) (a b BL BH : ℝ≥0∞)
    (hL : ∀ p ∈ Low, f p ≤ a * g p)
    (hH : ∀ p ∈ Lowᶜ, f p ≤ b * g p)
    (hBL : ∑' p : Low, g p ≤ BL) (hBH : ∑' p : ↥(Lowᶜ), g p ≤ BH) :
    ∑' p, f p ≤ a * BL + b * BH := by
  have hsplit : (∑' p : Low, f p) + (∑' p : ↥(Lowᶜ), f p) = ∑' p, f p :=
    ENNReal.summable.tsum_add_tsum_compl (f := f) ENNReal.summable
  rw [← hsplit]
  apply add_le_add
  · calc
      _ ≤ ∑' p : Low, a * g p := ENNReal.tsum_le_tsum (fun p => hL p p.property)
      _ = a * ∑' p : Low, g p := ENNReal.tsum_mul_left
      _ ≤ a * BL := mul_le_mul' le_rfl hBL
  · calc
      _ ≤ ∑' p : ↥(Lowᶜ), b * g p := ENNReal.tsum_le_tsum (fun p => hH p p.property)
      _ = b * ∑' p : ↥(Lowᶜ), g p := ENNReal.tsum_mul_left
      _ ≤ b * BH := mul_le_mul' le_rfl hBH

namespace DeGiorgi

open Classical in
/-- Analytic low/high alternatives on countably many actual parent balls give
finite b/e/f inventories, a common original-source energy gap, countably many
labels, and separate total content bounds. No packing conclusion is an input.
The b-ball radius is twice its parent radius; its doubled query is unchanged. -/
theorem exists_terminal_inventories_of_low_high_parent_content
    {d n k : ℕ} {P : Type*} [Countable P]
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (y : P → EuclideanSpace ℝ (Fin d)) (s : P → ℝ)
    (hs : ∀ p, 0 < s p) (Low : Set P) (hk : k ≤ d)
    {α C η β ξ ε M : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hC : 0 < C) (hη : 0 < η) (hβ : 0 < β) (hξ : 0 < ξ)
    (hlow : ∀ p ∈ Low, ball (y p) (20 * s p) ⊆ Ω ∧
      sSup ((fun z => regularizedDirichletEnergy hu z (16 * s p)) ''
        ball (y p) (s p)) < M - β)
    (hhigh : ∀ p ∈ Lowᶜ,
      IsQuantitativelySymmetric hu (k + 1) ε (y p) (4 * s p) ∨
      ∃ E F : Finset (EuclideanSpace ℝ (Fin d)), Disjoint E F ∧
        (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball (y p) (s p) ∧
        ball (y p) (s p) ⊆ ⋃ z ∈ E ∪ F, ball z (s p * α) ∧
        (∀ z ∈ E ∪ F, ball z (20 * (s p * α)) ⊆ Ω) ∧
        (∀ z ∈ E, sSup ((fun v => regularizedDirichletEnergy hu v
          (16 * (s p * α))) '' ball z (s p * α)) < M - ξ) ∧
        (∑ _z ∈ E, (s p * α) ^ k) ≤ C * s p ^ k ∧
        (∑ _z ∈ F, (s p * α) ^ k) ≤ η * s p ^ k)
    (BL BH : ℝ≥0∞)
    (hBL : ∑' p : Low, ENNReal.ofReal (s p) ^ k ≤ BL)
    (hBH : ∑' p : ↥(Lowᶜ), ENNReal.ofReal (s p) ^ k ≤ BH) :
    0 < min β ξ ∧
    ∃ B E F : P → Finset (EuclideanSpace ℝ (Fin d)),
      let re := fun p => if p ∈ Low then s p else s p * α
      let Q := fun p => B p ∪ (E p ∪ F p)
      (∀ p,
        (Q p : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball (y p) (s p) ∧
        (Q p).card ≤ max 1 ⌈(C + η) / α ^ d⌉₊ ∧
        Disjoint (B p) (E p ∪ F p) ∧ Disjoint (E p) (F p) ∧
        ball (y p) (s p) ⊆
          ((⋃ z ∈ B p, ball z (2 * s p)) ∪ (⋃ z ∈ E p, ball z (re p))) ∪
            (⋃ z ∈ F p, ball z (s p * α)) ∧
        (∀ z ∈ B p, IsQuantitativelySymmetric hu (k + 1) ε z (2 * (2 * s p))) ∧
        (∀ z ∈ E p, ball z (20 * re p) ⊆ Ω ∧
          sSup ((fun v => regularizedDirichletEnergy hu v (16 * re p)) ''
            ball z (re p)) < M - min β ξ) ∧
        (∀ z ∈ F p, ball z (20 * (s p * α)) ⊆ Ω)) ∧
      (⋃ p, (Q p : Set (EuclideanSpace ℝ (Fin d)))).Countable ∧
      Countable (Σ p : P, {z // z ∈ Q p}) ∧
      (∑' p, ∑ _z ∈ B p, ENNReal.ofReal (2 * s p) ^ k) ≤
        (2 : ℝ≥0∞) ^ k * BH ∧
      (∑' p, ∑ _z ∈ E p, ENNReal.ofReal (re p) ^ k) ≤
        BL + ENNReal.ofReal C * BH ∧
      (∑' p, ∑ _z ∈ F p, ENNReal.ofReal (s p * α) ^ k) ≤
        ENNReal.ofReal η * BH := by
  classical
  let re := fun p => if p ∈ Low then s p else s p * α
  let N := max 1 ⌈(C + η) / α ^ d⌉₊
  let G (p : P) (B E F : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
    (↑(B ∪ (E ∪ F)) : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball (y p) (s p) ∧
    (B ∪ (E ∪ F)).card ≤ N ∧ Disjoint B (E ∪ F) ∧ Disjoint E F ∧
    ball (y p) (s p) ⊆
      ((⋃ z ∈ B, ball z (2 * s p)) ∪ (⋃ z ∈ E, ball z (re p))) ∪
        (⋃ z ∈ F, ball z (s p * α)) ∧
    (∀ z ∈ B, IsQuantitativelySymmetric hu (k + 1) ε z (2 * (2 * s p))) ∧
    (∀ z ∈ E, ball z (20 * re p) ⊆ Ω ∧
      sSup ((fun v => regularizedDirichletEnergy hu v (16 * re p)) ''
        ball z (re p)) < M - min β ξ) ∧
    (∀ z ∈ F, ball z (20 * (s p * α)) ⊆ Ω)
  have hchoice (p : P) : ∃ B E F : Finset (EuclideanSpace ℝ (Fin d)),
      G p B E F ∧
      (∑ _z ∈ B, ENNReal.ofReal (2 * s p) ^ k) ≤
        (if p ∈ Low then 0 else (2 : ℝ≥0∞) ^ k) * ENNReal.ofReal (s p) ^ k ∧
      (∑ _z ∈ E, ENNReal.ofReal (re p) ^ k) ≤
        (if p ∈ Low then 1 else ENNReal.ofReal C) * ENNReal.ofReal (s p) ^ k ∧
      (∑ _z ∈ F, ENNReal.ofReal (s p * α) ^ k) ≤
        (if p ∈ Low then 0 else ENNReal.ofReal η) * ENNReal.ofReal (s p) ^ k := by
    by_cases hp : p ∈ Low
    · obtain ⟨hsource, hgap⟩ := hlow p hp
      refine ⟨∅, {y p}, ∅, ?_, ?_, ?_, ?_⟩
      · refine ⟨?_, ?_, by simp, by simp, ?_, by simp, ?_, by simp⟩
        · simpa only [Finset.empty_union, Finset.union_empty, Finset.coe_singleton] using
            singleton_subset_iff.mpr (mem_ball_self (hs p))
        · simpa only [Finset.empty_union, Finset.union_empty, Finset.card_singleton] using
            (le_max_left 1 ⌈(C + η) / α ^ d⌉₊)
        · intro z hz
          exact Or.inl (Or.inr (mem_iUnion.mpr ⟨y p, mem_iUnion.mpr
            ⟨by simp, by simpa only [re, ite_eq_left hp] using hz⟩⟩))
        · intro z hz
          have hzy : z = y p := by simpa only [Finset.mem_singleton] using hz
          subst z
          simpa only [re, ite_eq_left hp] using
            And.intro hsource (hgap.trans_le (sub_le_sub_left (min_le_left β ξ) M))
      · simp [hp]
      · simp [re, hp]
      · simp
    · rcases hhigh p hp with hsym | ⟨E, F, hdisj, hcenters, hcover, hsource, hgap, he, hf⟩
      · refine ⟨{y p}, ∅, ∅, ?_, ?_, ?_, ?_⟩
        · refine ⟨?_, ?_, by simp, by simp, ?_, ?_, by simp, by simp⟩
          · simpa only [Finset.union_empty, Finset.coe_singleton] using
              singleton_subset_iff.mpr (mem_ball_self (hs p))
          · simpa only [Finset.union_empty, Finset.card_singleton] using
              (le_max_left 1 ⌈(C + η) / α ^ d⌉₊)
          · intro z hz
            exact Or.inl (Or.inl (mem_iUnion.mpr ⟨y p, mem_iUnion.mpr
              ⟨by simp, ball_subset_ball (by linarith only [hs p]) hz⟩⟩))
          · intro z hz
            have hzy : z = y p := by simpa only [Finset.mem_singleton] using hz
            subst z
            simpa only [show (2 : ℝ) * (2 * s p) = 4 * s p by ring] using hsym
        · simp only [Finset.sum_singleton, ite_eq_right hp,
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_pow, ENNReal.ofReal_ofNat]
          exact le_rfl
        · simp
        · simp
      · refine ⟨∅, E, F, ?_, ?_, ?_, ?_⟩
        · refine ⟨?_, ?_, by simp, hdisj, ?_, by simp, ?_, ?_⟩
          · simpa only [Finset.empty_union] using hcenters
          · rw [Finset.empty_union]
            apply (Finset.card_union_le_ceil_of_equal_radius_content E F hk hα hα1
              (hs p) (by simpa only [mul_comm] using he)
              (by simpa only [mul_comm] using hf)).trans
            exact le_max_right _ _
          · intro z hz
            obtain ⟨w, hw⟩ := mem_iUnion.mp (hcover hz)
            obtain ⟨hwEF, hzw⟩ := mem_iUnion.mp hw
            rcases Finset.mem_union.mp hwEF with hwE | hwF
            · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨w, mem_iUnion.mpr
                ⟨hwE, by simpa only [re, ite_eq_right hp] using hzw⟩⟩))
            · exact Or.inr (mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨hwF, hzw⟩⟩)
          · intro z hz
            rw [show re p = s p * α by simp only [re, ite_eq_right hp]]
            exact ⟨hsource z (Finset.mem_union_left F hz),
              (hgap z hz).trans_le (sub_le_sub_left (min_le_right β ξ) M)⟩
          · exact fun z hz => hsource z (Finset.mem_union_right E hz)
        · simp
        · simp only [re, ite_eq_right hp]
          exact terminal_inventory_ofReal_sum_le E (mul_nonneg (hs p).le hα.le)
            (hs p).le hC.le he
        · simp only [ite_eq_right hp]
          exact terminal_inventory_ofReal_sum_le F (mul_nonneg (hs p).le hα.le)
            (hs p).le hη.le hf
  choose B E F hdata using hchoice
  let Q := fun p => B p ∪ (E p ∪ F p)
  have hb : (∑' p, ∑ _z ∈ B p, ENNReal.ofReal (2 * s p) ^ k) ≤
      (2 : ℝ≥0∞) ^ k * BH := by
    have hh := terminal_inventory_tsum_le_of_classes Low
      (fun p => ∑ _z ∈ B p, ENNReal.ofReal (2 * s p) ^ k)
      (fun p => ENNReal.ofReal (s p) ^ k) 0 ((2 : ℝ≥0∞) ^ k) BL BH
      (fun p hp => by simpa only [ite_eq_left hp] using (hdata p).2.1)
      (fun p hp => by simpa only [ite_eq_right hp] using (hdata p).2.1) hBL hBH
    simpa only [zero_mul, zero_add] using hh
  have he : (∑' p, ∑ _z ∈ E p, ENNReal.ofReal (re p) ^ k) ≤
      BL + ENNReal.ofReal C * BH := by
    have hh := terminal_inventory_tsum_le_of_classes Low
      (fun p => ∑ _z ∈ E p, ENNReal.ofReal (re p) ^ k)
      (fun p => ENNReal.ofReal (s p) ^ k) 1 (ENNReal.ofReal C) BL BH
      (fun p hp => by simpa only [ite_eq_left hp] using (hdata p).2.2.1)
      (fun p hp => by simpa only [ite_eq_right hp] using (hdata p).2.2.1) hBL hBH
    simpa only [one_mul] using hh
  have hf : (∑' p, ∑ _z ∈ F p, ENNReal.ofReal (s p * α) ^ k) ≤
      ENNReal.ofReal η * BH := by
    have hh := terminal_inventory_tsum_le_of_classes Low
      (fun p => ∑ _z ∈ F p, ENNReal.ofReal (s p * α) ^ k)
      (fun p => ENNReal.ofReal (s p) ^ k) 0 (ENNReal.ofReal η) BL BH
      (fun p hp => by simpa only [ite_eq_left hp] using (hdata p).2.2.2)
      (fun p hp => by simpa only [ite_eq_right hp] using (hdata p).2.2.2) hBL hBH
    simpa only [zero_mul, zero_add] using hh
  refine ⟨lt_min hβ hξ, B, E, F, fun p => (hdata p).1, ?_, ?_, hb, he, hf⟩
  · exact Set.countable_iUnion (fun p => (Q p).countable_toSet)
  · infer_instance

end DeGiorgi
end

/-!
# Allocation before the original-source terminal construction

Private scalar helpers for the first-alternative composition.
The high-parent bound is uniform in rank and independent of the low radius.
A strict global exceptional bound follows from a fixed reserve, without
asserting strictness after a countable sum of strict local inequalities.
-/

open scoped ENNReal
noncomputable section

private theorem terminal_parent_content_le_rank_uniform
    {d k : ℕ} (hk : k ≤ d) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hr₀1 : r₀ ≤ 1)
    (A : ℝ) :
    (5 : ℝ≥0∞) ^ d *
        ((80000 : ℝ≥0∞) ^ k *
          ENNReal.ofReal (1 + (1 + 10 * (A + 1) ^ 2) ^ d) *
            ENNReal.ofReal ((1 + 4 * (33 / 64 : ℝ) / r₀) ^ d) *
              (2 * (3200 : ℝ≥0∞) ^ k) * ENNReal.ofReal r₀ ^ k) ≤
      ENNReal.ofReal ((5 : ℝ) ^ d *
        ((80000 : ℝ) ^ d * (1 + (1 + 10 * (A + 1) ^ 2) ^ d) *
          (1 + 4 * (33 / 64 : ℝ) / r₀) ^ d * (2 * (3200 : ℝ) ^ d))) := by
  have h80000 : (80000 : ℝ≥0∞) ^ k ≤ 80000 ^ d :=
    pow_le_pow_right₀ (by norm_num) hk
  have h3200 : (3200 : ℝ≥0∞) ^ k ≤ 3200 ^ d :=
    pow_le_pow_right₀ (by norm_num) hk
  have hrpow : ENNReal.ofReal r₀ ^ k ≤ 1 := by
    apply (pow_le_pow_left' ?_ k).trans_eq (one_pow k)
    exact (ENNReal.ofReal_le_ofReal hr₀1).trans_eq ENNReal.ofReal_one
  calc
    _ ≤ (5 : ℝ≥0∞) ^ d *
        ((80000 : ℝ≥0∞) ^ d *
          ENNReal.ofReal (1 + (1 + 10 * (A + 1) ^ 2) ^ d) *
            ENNReal.ofReal ((1 + 4 * (33 / 64 : ℝ) / r₀) ^ d) *
              (2 * (3200 : ℝ≥0∞) ^ d) * 1) := by
      gcongr
    _ = _ := by
      simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_pow,
        ENNReal.ofReal_ofNat, mul_one]

private theorem terminal_rank_uniform_content_pos
    (d : ℕ) {r₀ : ℝ} (hr₀ : 0 < r₀) (A : ℝ) :
    0 < (5 : ℝ) ^ d *
      ((80000 : ℝ) ^ d * (1 + (1 + 10 * (A + 1) ^ 2) ^ d) *
        (1 + 4 * (33 / 64 : ℝ) / r₀) ^ d * (2 * (3200 : ℝ) ^ d)) := by
  positivity

private theorem terminal_exceptional_content_allocation
    {η H : ℝ} (hη : 0 < η) (hH : 0 ≤ H) :
    let ηlocal := η / (2 * (H + 1))
    0 < ηlocal ∧ ηlocal ≤ η / 2 ∧
      ∀ B : ℝ≥0∞, B ≤ ENNReal.ofReal H →
        ENNReal.ofReal ηlocal * B < ENNReal.ofReal (η / 2) := by
  dsimp only
  have hden : 0 < 2 * (H + 1) := by positivity
  have hlocal : 0 < η / (2 * (H + 1)) := div_pos hη hden
  have hbound : η / (2 * (H + 1)) ≤ η / 2 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith only [mul_nonneg hη.le hH]
  have hproduct : η / (2 * (H + 1)) * H < η / 2 := by
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hden).mpr
    nlinarith only [hη]
  refine ⟨hlocal, hbound, ?_⟩
  intro B hB
  calc
    ENNReal.ofReal (η / (2 * (H + 1))) * B ≤
        ENNReal.ofReal (η / (2 * (H + 1))) * ENNReal.ofReal H :=
      mul_le_mul' le_rfl hB
    _ = ENNReal.ofReal (η / (2 * (H + 1)) * H) :=
      (ENNReal.ofReal_mul hlocal.le).symm
    _ < ENNReal.ofReal (η / 2) :=
      (ENNReal.ofReal_lt_ofReal_iff (half_pos hη)).mpr hproduct

end

/-!
# Rank-uniform arithmetic for the terminal marker insertion

Private rank-uniform estimate for the first-alternative proof.
The original exact marker endpoint supplies the left side. This helper only
replaces its numerical rank-dependent coefficients by finite dimension bounds.
It does not assume or produce a carrier, parent sum, or marker packing.
-/

open scoped ENNReal
noncomputable section

private theorem terminal_marker_content_le_rank_uniform
    {d k : ℕ} (hk : k ≤ d) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hr₀1 : r₀ ≤ 1)
    (N : ℕ) {Coff HL HH : ℝ} (hCoff : 0 ≤ Coff) (hHL : 0 ≤ HL) (hHH : 0 ≤ HH) :
    ((51200 : ℝ≥0∞) ^ k + (819200 : ℝ≥0∞) ^ k) *
        (ENNReal.ofReal ((1 + 4 * (33 / 64 : ℝ) / r₀) ^ d) *
          (2 * (3200 : ℝ≥0∞) ^ k) * ENNReal.ofReal r₀ ^ k) +
      (N : ℝ≥0∞) * ENNReal.ofReal (2 * (16 * (Coff + 1)) + 1) ^ k *
        (ENNReal.ofReal HL + ENNReal.ofReal HH) ≤
      ENNReal.ofReal (((51200 : ℝ) ^ d + (819200 : ℝ) ^ d) *
        ((1 + 4 * (33 / 64 : ℝ) / r₀) ^ d * (2 * (3200 : ℝ) ^ d)) +
        N * (2 * (16 * (Coff + 1)) + 1) ^ d * (HL + HH)) := by
  have h51200 : (51200 : ℝ≥0∞) ^ k ≤ 51200 ^ d :=
    pow_le_pow_right₀ (by norm_num) hk
  have h819200 : (819200 : ℝ≥0∞) ^ k ≤ 819200 ^ d :=
    pow_le_pow_right₀ (by norm_num) hk
  have h3200 : (3200 : ℝ≥0∞) ^ k ≤ 3200 ^ d :=
    pow_le_pow_right₀ (by norm_num) hk
  have hrpow : ENNReal.ofReal r₀ ^ k ≤ 1 := by
    apply (pow_le_pow_left' ?_ k).trans_eq (one_pow k)
    exact (ENNReal.ofReal_le_ofReal hr₀1).trans_eq ENNReal.ofReal_one
  have hbase : (1 : ℝ) ≤ 2 * (16 * (Coff + 1)) + 1 :=
    le_add_of_nonneg_left (by positivity)
  have hfactor : ENNReal.ofReal (2 * (16 * (Coff + 1)) + 1) ^ k ≤
      ENNReal.ofReal (2 * (16 * (Coff + 1)) + 1) ^ d := by
    apply pow_le_pow_right₀ _ hk
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hbase
  calc
    _ ≤ ((51200 : ℝ≥0∞) ^ d + (819200 : ℝ≥0∞) ^ d) *
        (ENNReal.ofReal ((1 + 4 * (33 / 64 : ℝ) / r₀) ^ d) *
          (2 * (3200 : ℝ≥0∞) ^ d) * 1) +
        (N : ℝ≥0∞) * ENNReal.ofReal (2 * (16 * (Coff + 1)) + 1) ^ d *
          (ENNReal.ofReal HL + ENNReal.ofReal HH) := by
      gcongr
    _ = _ := by
      simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul,
        ENNReal.ofReal_pow, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, mul_one]

end

/-!
# The original-source proper-rank alternative with terminal inventories

The original-source proper-rank alternative constructs one
Gram family and retains its complete tuple; terminal data refer to that same D.
The arbitrary requested pinching tolerance remains visible in parameter order.
No relative annular-region identification or endpoint rank d is claimed.
-/

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section

private theorem terminal_colored_subtype_tsum_eq
    {I X : Type*} (J : I → Set X) (S : Set X) (f : X → ℝ≥0∞) :
    (∑' p : {p : Σ i : I, {y // y ∈ J i} // p.2.1 ∈ S}, f p.1.2.1) =
      ∑' p : Σ i : I, {y // y ∈ J i ∩ S}, f p.2.1 := by
  let e : {p : Σ i : I, {y // y ∈ J i} // p.2.1 ∈ S} ≃
      (Σ i : I, {y // y ∈ J i ∩ S}) :=
    { toFun := fun p => ⟨p.1.1, ⟨p.1.2.1, p.1.2.2, p.2⟩⟩
      invFun := fun p => ⟨⟨p.1, ⟨p.2.1, p.2.2.1⟩⟩, p.2.2.2⟩
      left_inv := by rintro ⟨⟨i, ⟨y, hy⟩⟩, hS⟩; rfl
      right_inv := by rintro ⟨i, ⟨y, hy, hS⟩⟩; rfl }
  exact e.tsum_eq (fun p => f p.2.1)

namespace DeGiorgi

open Classical in
/-- One original-source proper-rank alternative retains the complete joint
Gram family and constructs countable terminal inventories for its positive
cutoff tube. The high exceptional allocation precedes all analytic tolerances;
the near-maximal anchor is requested at the terminal loss before the map.
The terminal energy gap and every source ball use the original baseline. The
final mixed packing bound uses the same zero-cutoff carrier and inventories. -/
theorem exists_fixed_cutoff_bounds_original_source_first_gram_terminal_cover_full_rectifiable
    (d : ℕ) (hd : 0 < d) :
    ∃ M₁ M₂ : ℝ≥0, ∀ (Λ : ℝ), 0 ≤ Λ →
      ∀ {δann εann ζ ν : ℝ}, 0 < δann → 0 < εann → 0 < ζ → 0 < ν →
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    let r₀ : ℝ := (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128
    let H : ℝ → ℝ := fun A => (5 : ℝ) ^ d *
      ((80000 : ℝ) ^ d * (1 + (1 + 10 * (A + 1) ^ 2) ^ d) *
        (1 + 4 * (33 / 64 : ℝ) / r₀) ^ d * (2 * (3200 : ℝ) ^ d))
    let ηlocal := ν / (2 * (H 400 + 1))
    ∃ α C_local : ℝ, ∃ Ncolor : ℕ, ∃ g η h ξ C b ξ_local Cmarker : ℝ,
      0 < α ∧ α ≤ 1 / 32 ∧ 0 < C_local ∧ Ncolor ≤ 5 ^ d ∧
      0 < g ∧ 0 < η ∧ 0 < h ∧ 0 < ξ ∧ 0 < C ∧
      0 < b ∧ b ≤ g / 2 ∧ 0 < ξ_local ∧ 0 < Cmarker ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)),
      IsDomainStationary hu →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ → ∀ k : ℕ, k < d →
      let M := sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1)
      (
        ∃ r > (0 : ℝ), r ≤ 1 / 32 ∧
          ∃ E F : Finset (EuclideanSpace ℝ (Fin d)),
            Disjoint E F ∧
            (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball o 1 ∧
            ball o 1 ⊆ ⋃ z ∈ E ∪ F, ball z r ∧
            (∀ z ∈ E ∪ F, ball z (20 * r) ⊆ ball o 20) ∧
            (∀ z ∈ E, sSup ((fun y => regularizedDirichletEnergy hu y (16 * r)) ''
              ball z r) < M - ξ) ∧
            (∑ _z ∈ E, r ^ k) ≤ C ∧ (∑ _z ∈ F, r ^ k) < ν ∧
            ∀ {I : Type*} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ)
              {R : ℝ}, 0 ≤ R →
              Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
              (∀ i, (ball (x i) (s i / 2) ∩
                (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d)))).Nonempty) →
              (∀ i, ball (x i) (s i) ⊆ ball o R) →
              ∑' i, ENNReal.ofReal (s i) ^ k ≤
                ENNReal.ofReal C * ENNReal.ofReal R ^ k
      ) ∨
        (∃ a ∈ ball o 1, ball o 1 ⊆ ball a 5 ∧
          IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 ∧
          (5 : ℝ) ^ k ≤ (5 : ℝ) ^ d) ∨
        (∃ (a : EuclideanSpace ℝ (Fin d))
          (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
          a ∈ ball o 1 ∧ Module.finrank ℝ P₀ = k ∧
          regularizedDirichletEnergy hu a 16 ≤ M ∧
          M - h ≤ regularizedDirichletEnergy hu a 1 ∧
          weakSymmetryEnergy hu P₀ a 4 < η ∧
          ¬ IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 ∧
          have hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
          have cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
            (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε₀ M)
            (P₀ : Set (EuclideanSpace ℝ (Fin d)))
          have Δ := Real.toNNReal ((10 : ℝ) ^ 13 *
            (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε₀) +
              16 * (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)))
          have q := fun x r => if cv x < r then r
            else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
          ∃ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
          ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
            (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
              (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
          ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball o 2) \
                  ⋃ j, range (f j)) = 0) ∧
            (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) ≤ 1 / 1000 ∧
            (3 * (4 * (10 : ℝ) ^ 16) ^ d * (7 * g) +
              2 * (((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) +
                (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)) ^ 2) *
                ((4 / ((2 : ℝ) ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) *
                  ((2 : ℝ) ^ (2 - (d : ℝ)) * Λ))) < δann ∧
            (IsFiniteMeasure ((Measure.sphericalHausdorffMeasure k :
              Measure (EuclideanSpace ℝ (Fin d))).restrict
                (range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) ∧
            (∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
              ball x R ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) →
              (∫⁻ y in ball x R, ∫⁻ t in Icc (cv ((2 : ℝ) • y) / 2) (2 * R),
                Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
                  (fun z => cv ((2 : ℝ) • z) / 2)
                  (fun z s => (L ((2 : ℝ) • z) (2 * s)).map
                    (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)))
                  y t ((10 : ℝ) ^ 13) ^ 2
                    ∂(volume.withDensity (fun t : ℝ => ENNReal.ofReal t⁻¹))
                      ∂(Measure.sphericalHausdorffMeasure k :
                        Measure (EuclideanSpace ℝ (Fin d))).restrict
                          (range (D.limitMap hF) ∩
                            ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) < ∞) ∧
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) \
                  ⋃ j, range (f j)) = 0) ∧
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball o 1) \
                  ⋃ j, range (f j)) = 0) ∧
            (∀ x ∈ range (D.limitMap hF),
              x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (49 / 64) →
              ∀ R : ℝ, 0 < R →
                R ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128 →
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                (range (D.limitMap hF) ∩ ball x R) ≤
                  (2 : ℝ≥0∞) * ENNReal.ofReal (3200 * R) ^ k) ∧
            (∀ m : ℕ, 2 ≤ m →
              ∀ x ∈ D.finiteImage hF m, ‖x‖ < (25 / 32 : ℝ) →
              ∀ r : ℝ, 0 < r →
                r ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) * (25 / 32 - ‖x‖) →
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                (D.finiteImage hF m ∩ ball x r) ≤ 2 * ENNReal.ofReal (r ^ k)) ∧
            Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 ∧
            (have M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
             have k₀ : ℝ≥0 := 4 * (1 + 3 * M)
             have F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
             have B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
             have B₁ := F B₀
             have B₂ := F B₁
             ((B₂ * Δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δann / 200)) ∧
            weakSymmetryEnergy hu P₀ a 8 < g ∧
            (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) ∧
            (∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → cv x ≤ r →
              ∃ (z : EuclideanSpace ℝ (Fin d))
                (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
                windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
                    k g ε₀ M z (q x r) ∧ dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
                Module.finrank ℝ P = k ∧
                (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
                  (∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw P y) ≤
                    ∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw Q y) ∧
                w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < 7 * g ∧
                ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * ((10 : ℝ) ^ 16 * r) ^ 2 * g / ε₀ ∧
                w ∈ ball x r ∧
                (∀ y ∈ ball z ((10 : ℝ) ^ 16 * r / 2),
                  (ε₀ * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                      (24 * ((k : ℝ) + 1))) *
                    (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                      ((10 : ℝ) ^ 16 * r / 2) ^ 2) ≤
                    ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                      (regularizedDirichletEnergy hw y (4 * ((10 : ℝ) ^ 16 * r / 2)) -
                        regularizedDirichletEnergy hw y ((10 : ℝ) ^ 16 * r / 2))) ∧
                L x r = AffineSubspace.mk' w P) ∧
            have K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
            have c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
            have ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
            ∀ x ∈ K ∩ ball a 4,
              0 ≤ c x ∧ c x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
              (0 < c x →
                0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
                  regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) < ζ) ∧
              (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
                Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
                0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
                  regularizedDirichletEnergy hu x 8 - density < ζ) ∧
              ∀ r : ℝ, ρ x < r → r ≤ 4 →
                IsQuantitativelySymmetric hu k δann x r ∧
                  ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
                  ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                    Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                    hausdorffEDist (K ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                      ENNReal.ofReal (δann * r)) ∧
            let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
            let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
            let T := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
              dist y x ≤ min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100}
            let Λloc := (20 : ℝ) ^ ((d : ℝ) - 2) * (4 : ℝ) ^ (2 - (d : ℝ)) * Λ
            let ρlow := min (1 / 32 : ℝ) ((b / 2) / (8 * (Λloc + 1)))
            ∃ (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
              (s : EuclideanSpace ℝ (Fin d) → ℝ)
              (J : Fin Ncolor → Set (EuclideanSpace ℝ (Fin d))),
              (∀ y ∈ T, w y ∈ K ∧ 0 < c (w y) ∧
                c (w y) ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
                dist y (w y) ≤ c (w y) / 100 ∧ 0 < s y ∧ s y ≤ 1 / 2 ∧
                ball y (4 * s y) ⊆ ball o 20) ∧
              (∀ i, J i ⊆ T ∧ (J i).Countable ∧
                (J i).PairwiseDisjoint (fun y => closedBall y (s y / 2))) ∧
              (T ⊆ ⋃ i, ⋃ y ∈ J i, ball y (s y / 2)) ∧
              let P := Σ i : Fin Ncolor, {y // y ∈ J i}
              let Low := {p : P | s p.2.1 = (c (w p.2.1) / 50) * ρlow ∧
                ball p.2.1 (20 * s p.2.1) ⊆ ball o 20 ∧
                sSup ((fun z => regularizedDirichletEnergy hu z (16 * s p.2.1)) ''
                  ball p.2.1 (s p.2.1)) < M - b / 2}
              ∃ B E F : P → Finset (EuclideanSpace ℝ (Fin d)),
                let re := fun p : P => @ite ℝ (p ∈ Low) (Classical.propDecidable _)
                  (s p.2.1) (s p.2.1 * α)
                let Q := fun p : P => B p ∪ (E p ∪ F p)
                (∀ p : P,
                  (Q p : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball p.2.1 (s p.2.1) ∧
                  (Q p).card ≤ max 1 ⌈(C_local + ηlocal) / α ^ d⌉₊ ∧
                  Disjoint (B p) (E p ∪ F p) ∧ Disjoint (E p) (F p) ∧
                  ball p.2.1 (s p.2.1) ⊆
                    ((⋃ z ∈ B p, ball z (2 * s p.2.1)) ∪
                      (⋃ z ∈ E p, ball z (re p))) ∪
                        (⋃ z ∈ F p, ball z (s p.2.1 * α)) ∧
                  (∀ z ∈ B p,
                    IsQuantitativelySymmetric hu (k + 1) ε₀ z (2 * (2 * s p.2.1)) ∧
                      ball z (4 * s p.2.1) ⊆ ball o 20) ∧
                  (∀ z ∈ E p, ball z (20 * re p) ⊆ ball o 20 ∧
                    sSup ((fun v => regularizedDirichletEnergy hu v (16 * re p)) ''
                      ball z (re p)) < M - ξ) ∧
                  (∀ z ∈ F p, ball z (20 * (s p.2.1 * α)) ⊆ ball o 20)) ∧
                (⋃ p, (Q p : Set (EuclideanSpace ℝ (Fin d)))).Countable ∧
                Countable (Σ p : P, {z // z ∈ Q p}) ∧
                (∀ p : P, dist p.2.1 (w p.2.1) ≤
                  max 4 (1 / (2 * ρlow)) * s p.2.1 ∧
                  w p.2.1 ∈ K ∩ ball a (129 / 64)) ∧
                (∑' p : P, ENNReal.ofReal (s p.2.1) ^ k) ≤
                  ENNReal.ofReal (H (50 / ρlow)) + ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ B p, ENNReal.ofReal (2 * s p.2.1) ^ k) ≤
                  (2 : ℝ≥0∞) ^ d * ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ E p, ENNReal.ofReal (re p) ^ k) ≤
                  ENNReal.ofReal (H (50 / ρlow)) +
                    ENNReal.ofReal C_local * ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ F p, ENNReal.ofReal (s p.2.1 * α) ^ k) <
                  ENNReal.ofReal ν ∧
                ∀ {I : Type*} (z : I → EuclideanSpace ℝ (Fin d)) (t : I → ℝ),
                  Pairwise (fun i j => Disjoint (ball (z i) (t i)) (ball (z j) (t j))) →
                  (∀ i, ball (z i) (t i) ⊆ ball o 4) →
                  (∀ i, (ball (z i) (t i / 2) ∩
                    ((K ∩ ball o 1 ∩ {x | c x = 0}) ∪
                      ⋃ p : P, (Q p : Set (EuclideanSpace ℝ (Fin d))))).Nonempty) →
                  ∑' i, ENNReal.ofReal (t i) ^ k ≤ ENNReal.ofReal Cmarker) := by
  classical
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  obtain ⟨M₁, M₂, hparameters⟩ :=
    exists_fixed_cutoff_bounds_windowed_annular_gram_rectifiable_full_original_ball d hd
  refine ⟨M₁, M₂, ?_⟩
  intro Λ hΛ δann εann ζ ν hδann hεann hζ hν
  dsimp only
  let F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
  let εmid := F * εann
  let ε₀ := (2 : ℝ) ^ (d + 1) * εmid
  let ε₁ := F * ε₀
  let r₀ : ℝ := (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128
  let H : ℝ → ℝ := fun A => (5 : ℝ) ^ d *
    ((80000 : ℝ) ^ d * (1 + (1 + 10 * (A + 1) ^ 2) ^ d) *
      (1 + 4 * (33 / 64 : ℝ) / r₀) ^ d * (2 * (3200 : ℝ) ^ d))
  let ηlocal := ν / (2 * (H 400 + 1))
  have hr₀ : 0 < r₀ := by dsimp only [r₀]; positivity
  have hr₀1 : r₀ ≤ 1 := by norm_num [r₀]
  have hH (A : ℝ) : 0 < H A := terminal_rank_uniform_content_pos d hr₀ A
  obtain ⟨hηlocal, _, hreserve⟩ := terminal_exceptional_content_allocation hν (hH 400).le
  obtain ⟨α, hα, hα32, C_local, hC_local, Ncolor, hNcolor, hterminalParameters⟩ :=
    exists_countable_original_source_actual_carrier_parent_content d hd hηlocal
  obtain ⟨g, η, hJoint, hg, hη, hhJoint, hproduce⟩ :=
    hparameters Λ hΛ hδann hεann hζ
  obtain ⟨κ, hκ, hκJoint, b, hb, hbg, ξ_local, hξ_local, hterminal⟩ :=
    hterminalParameters hΛ hg hhJoint
  obtain ⟨ξ_initial, hξ_initial, C_initial, hC_initial, hdichotomy⟩ :=
    exists_original_baseline_symmetric_anchor_or_energy_drop_cover d hd
      hΛ hη (half_pos hν) hκ
  let ξ := min ξ_initial (min (b / 2) ξ_local)
  have hξ : 0 < ξ := lt_min hξ_initial (lt_min (half_pos hb) hξ_local)
  have hξinitial : ξ ≤ ξ_initial := min_le_left _ _
  have hξlocal : ξ ≤ min (b / 2) ξ_local := min_le_right _ _
  let Λloc := (20 : ℝ) ^ ((d : ℝ) - 2) * (4 : ℝ) ^ (2 - (d : ℝ)) * Λ
  let ρlow := min (1 / 32 : ℝ) ((b / 2) / (8 * (Λloc + 1)))
  have hρ : 0 < ρlow := by
    have hΛloc : 0 ≤ Λloc := by dsimp only [Λloc]; positivity
    exact lt_min (by norm_num) (div_pos (half_pos hb) (by positivity))
  let Ninv : ℕ := max 1 ⌈(C_local + ηlocal) / α ^ d⌉₊
  let Coff : ℝ := max 4 (1 / (2 * ρlow))
  have hCoff : 0 ≤ Coff := le_trans (by norm_num) (le_max_left _ _)
  let Cmarker : ℝ := ((51200 : ℝ) ^ d + (819200 : ℝ) ^ d) *
    ((1 + 4 * (33 / 64 : ℝ) / r₀) ^ d * (2 * (3200 : ℝ) ^ d)) +
    Ninv * (2 * (16 * (Coff + 1)) + 1) ^ d * (H (50 / ρlow) + H 400)
  have hCmarker : 0 < Cmarker := by
    have hHL := hH (50 / ρlow)
    have hHH := hH 400
    dsimp only [Cmarker]
    positivity
  refine ⟨α, C_local, Ncolor, g, η, κ, ξ, C_initial, b, ξ_local, Cmarker,
    hα, hα32, hC_local, hNcolor, hg, hη, hκ, hξ, hC_initial, hb, hbg, hξ_local,
    hCmarker, ?_⟩
  intro n u o hu hstat henergy k hkd
  let M := sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1)
  rcases hdichotomy o hu hstat henergy k with hanchor | hcover
  · obtain ⟨a, ha, hnear, _, _, P₀, hP₀, hscore⟩ := hanchor
    by_cases hhigh : IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10
    · right
      left
      refine ⟨a, ha, ?_, hhigh, ?_⟩
      · intro x hx
        have hxo : dist x o < 1 := hx
        have hoa : dist o a < 1 := by simpa only [mem_ball, dist_comm] using ha
        exact (dist_triangle x o a).trans_lt (by linarith only [hxo, hoa])
      · exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) hkd.le
    · right
      right
      have hbounded : BddAbove ((fun y => regularizedDirichletEnergy hu y 16) ''
          ball o 1) := by
        refine ⟨‖(16 : ℝ) ^ (2 - (d : ℝ))‖ *
          (∫ y in ball o 20, weakEnergyDensity hu y), ?_⟩
        rintro _ ⟨y, _, rfl⟩
        exact (le_abs_self _).trans
          (by simpa only [Real.norm_eq_abs] using norm_regularizedDirichletEnergy_le hu y 16)
      have hupper : regularizedDirichletEnergy hu a 16 ≤ M :=
        le_csSup hbounded ⟨a, ha, rfl⟩
      have hnearJoint : M - hJoint ≤ regularizedDirichletEnergy hu a 1 :=
        (sub_le_sub_left hκJoint M).trans hnear
      obtain ⟨L, hF, D, halpha, hplane, hdata⟩ :=
        hproduce n u o hu a P₀ k M hstat ha hkd hP₀ henergy
          hupper hnearJoint hscore hhigh
      obtain ⟨hfiniteLarge, hlocalLarge, hcoverLarge, hphysicalLarge, hremaining⟩ := hdata
      let νcarrier : Measure (EuclideanSpace ℝ (Fin d)) := Measure.sphericalHausdorffMeasure k
      let Kn := range (D.limitMap hF)
      let Tsmall := Kn ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64)
      let Tlarge := Kn ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (49 / 64)
      have hsub : Tsmall ⊆ Tlarge :=
        inter_subset_inter_right _ (ball_subset_ball (by norm_num))
      have hfiniteSmall : IsFiniteMeasure (νcarrier.restrict Tsmall) := by
        let : IsFiniteMeasure (νcarrier.restrict Tlarge) := hfiniteLarge
        exact ⟨(Measure.restrict_mono_set νcarrier hsub univ).trans_lt (measure_lt_top _ _)⟩
      have hlocalSmall (x : EuclideanSpace ℝ (Fin d)) (R : ℝ) (hR : 0 < R)
          (hball : ball x R ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) :=
        (lintegral_mono'
          (Measure.restrict_mono_measure (Measure.restrict_mono_set νcarrier hsub) (ball x R))
          (show _ ≤ _ from le_rfl)).trans_lt
            (hlocalLarge x R hR (hball.trans (ball_subset_ball (by norm_num))))
      have hcoverSmall :
          ∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
            (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
            νcarrier ((Kn ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) \
              ⋃ j, range (f j)) = 0 := by
        obtain ⟨f, hf, hnull⟩ := hcoverLarge
        refine ⟨f, hf, le_antisymm ?_ zero_le⟩
        exact (measure_mono (sdiff_subset_sdiff_left
          (inter_subset_inter_right _
            (ball_subset_ball (show (1 / 2 : ℝ) ≤ 3 / 4 by norm_num))))).trans hnull.le
      have hphysicalSmall :
          ∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
            (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
            νcarrier ((range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball o 1) \
              ⋃ j, range (f j)) = 0 := by
        obtain ⟨f, hf, hnull⟩ := hphysicalLarge
        refine ⟨f, hf, le_antisymm ?_ zero_le⟩
        exact (measure_mono (sdiff_subset_sdiff_left
          (inter_subset_inter_right _
            (ball_subset_ball (show (1 : ℝ) ≤ 2 by norm_num))))).trans hnull.le
      have hdata := And.intro hfiniteSmall (And.intro hlocalSmall
        (And.intro hcoverSmall (And.intro hphysicalSmall hremaining)))
      refine ⟨a, P₀, ha, hP₀, hupper, hnear, hscore, hhigh,
        L, hF, D, hphysicalLarge, halpha, hplane, hdata, ?_⟩
      let hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
      let τ : ℝ := 1 / (10 : ℝ) ^ 16
      let cv := witnessRadiusEnvelope (1 / 2) τ
        (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3)
          1 k g ε₀ M) (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      let Ln := fun x r => (L ((2 : ℝ) • x) (2 * r)).map
        (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
      let Δ := Real.toNNReal ((10 : ℝ) ^ 13 *
        (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε₀) +
          16 * (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)))
      let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
      let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
      let T := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
        dist y x ≤ min (c x) (2 * τ) / 100}
      rcases hdata with ⟨_, _, _, _, hupperOuter, _, _, hB₂, _, _, _, hpoints⟩
      have hupperK : ∀ x ∈ range (D.limitMap hF),
          x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64) →
          ∀ R : ℝ, 0 < R → R ≤ r₀ →
          (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
            (range (D.limitMap hF) ∩ ball x R) ≤
              (2 : ℝ≥0∞) * ENNReal.ofReal (3200 * R) ^ k := by
        intro x hx hx0 R hR hRcap
        exact hupperOuter x hx (ball_subset_ball (by norm_num) hx0) R hR hRcap
      have hreg :
          let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
          let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
          let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
          let B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
          F (F B₀) * Δ ≤ 1 / 100000 := by
        apply NNReal.coe_le_coe.mp
        change _ ≤ (1 / 100000 : ℝ)
        exact hB₂.trans (min_le_left (1 / 100000 : ℝ) (δann / 200))
      have hcap : ∀ x ∈ K ∩ ball a 4, c x ≤ 2 * τ :=
        fun x hx => (hpoints x hx).2.1
      obtain ⟨w, s, J, hlocal, hJ, hcover, hHcontent, hLcontent⟩ :=
        hterminal o hu hstat henergy a ha hnear k ε₀
          (P₀ : Set (EuclideanSpace ℝ (Fin d))) M₁ M₂ Δ Ln hF D hreg hupperK hcap
      let LowY := {y | s y = (c (w y) / 50) * ρlow ∧
        ball y (20 * s y) ⊆ ball o 20 ∧
        sSup ((fun z => regularizedDirichletEnergy hu z (16 * s y)) ''
          ball y (s y)) < M - b / 2}
      let P := Σ i : Fin Ncolor, {y // y ∈ J i}
      let : ∀ i : Fin Ncolor, Countable {y // y ∈ J i} :=
        fun i => (hJ i).2.1.to_subtype
      let : Countable P := inferInstance
      let Low : Set P := {p | p.2.1 ∈ LowY}
      have hparent (p : P) : p.2.1 ∈ T := (hJ p.1).1 p.2.2
      have hs (p : P) : 0 < s p.2.1 := (hlocal p.2.1 (hparent p)).2.2.2.2.1
      let Bparent : ℝ → ℝ≥0∞ := fun A =>
        (5 : ℝ≥0∞) ^ d *
          ((80000 : ℝ≥0∞) ^ k *
            ENNReal.ofReal (1 + (1 + 10 * (A + 1) ^ 2) ^ d) *
              ENNReal.ofReal ((1 + 4 * (33 / 64 : ℝ) / r₀) ^ d) *
                (2 * (3200 : ℝ≥0∞) ^ k) * ENNReal.ofReal r₀ ^ k)
      have hBparent (A : ℝ) : Bparent A ≤ ENNReal.ofReal (H A) :=
        terminal_parent_content_le_rank_uniform hkd.le hr₀.le hr₀1 A
      have hBL : (∑' p : Low, ENNReal.ofReal (s p.1.2.1) ^ k) ≤
          ENNReal.ofReal (H (50 / ρlow)) := by
        change (∑' p : {p : Σ i : Fin Ncolor, {y // y ∈ J i} // p.2.1 ∈ LowY},
          ENNReal.ofReal (s p.1.2.1) ^ k) ≤ _
        rw [terminal_colored_subtype_tsum_eq J LowY
          (fun y => ENNReal.ofReal (s y) ^ k)]
        exact hLcontent.trans (hBparent _)
      have hBH : (∑' p : ↥(Lowᶜ), ENNReal.ofReal (s p.1.2.1) ^ k) ≤
          ENNReal.ofReal (H 400) := by
        change (∑' p : {p : Σ i : Fin Ncolor, {y // y ∈ J i} // p.2.1 ∈ LowYᶜ},
          ENNReal.ofReal (s p.1.2.1) ^ k) ≤ _
        rw [terminal_colored_subtype_tsum_eq J LowYᶜ
          (fun y => ENNReal.ofReal (s y) ^ k)]
        exact hHcontent.trans (hBparent _)
      have hlow : ∀ p ∈ Low, ball p.2.1 (20 * s p.2.1) ⊆ ball o 20 ∧
          sSup ((fun z => regularizedDirichletEnergy hu z (16 * s p.2.1)) ''
            ball p.2.1 (s p.2.1)) < M - b / 2 := fun _ hp => hp.2
      have hhighLocal : ∀ p ∈ Lowᶜ,
          IsQuantitativelySymmetric hu (k + 1) ε₀ p.2.1 (4 * s p.2.1) ∨
          ∃ E F : Finset (EuclideanSpace ℝ (Fin d)), Disjoint E F ∧
            (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball p.2.1 (s p.2.1) ∧
            ball p.2.1 (s p.2.1) ⊆ ⋃ z ∈ E ∪ F, ball z (s p.2.1 * α) ∧
            (∀ z ∈ E ∪ F, ball z (20 * (s p.2.1 * α)) ⊆ ball o 20) ∧
            (∀ z ∈ E, sSup ((fun v => regularizedDirichletEnergy hu v
              (16 * (s p.2.1 * α))) '' ball z (s p.2.1 * α)) < M - ξ_local) ∧
            (∑ _z ∈ E, (s p.2.1 * α) ^ k) ≤ C_local * s p.2.1 ^ k ∧
            (∑ _z ∈ F, (s p.2.1 * α) ^ k) ≤ ηlocal * s p.2.1 ^ k := by
        intro p hp
        rcases (hlocal p.2.1 (hparent p)).2.2.2.2.2.2.2 with hl | hh
        · exact (hp hl).elim
        · rcases hh.2 with hsym | ⟨E, F, hdisj, hcenters, hcover, hsource, hgap, he, hf⟩
          · exact Or.inl hsym
          · exact Or.inr ⟨E, F, hdisj, hcenters, hcover, hsource, hgap, he, hf.le⟩
      obtain ⟨_, B, E, Fset, hpieces, hcount, hlabels, hbcontent, hecontent, hfcontent⟩ :=
        exists_terminal_inventories_of_low_high_parent_content hu
          (fun p : P => p.2.1) (fun p : P => s p.2.1) hs Low hkd.le hα
          (hα32.trans (by norm_num)) hC_local hηlocal (half_pos hb) hξ_local
          hlow hhighLocal (ENNReal.ofReal (H (50 / ρlow)))
          (ENNReal.ofReal (H 400)) hBL hBH
      have hgeometry (p : P) : dist p.2.1 (w p.2.1) ≤ Coff * s p.2.1 ∧
          w p.2.1 ∈ K ∩ ball a (129 / 64) := by
        have hloc := hlocal p.2.1 (hparent p)
        refine ⟨?_, hloc.1, ?_⟩
        · by_cases hp : p ∈ Low
          · have heq : c (w p.2.1) / 100 = (1 / (2 * ρlow)) * s p.2.1 := by
              rw [one_div_mul_eq_div]
              apply (eq_div_iff (ne_of_gt (mul_pos (by norm_num) hρ))).mpr
              rw [hp.1]
              ring
            exact hloc.2.2.2.1.trans (heq.le.trans
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (hs p).le))
          · rcases hloc.2.2.2.2.2.2.2 with hl | hh
            · exact (hp hl).elim
            · have hoff : dist p.2.1 (w p.2.1) ≤ 4 * s p.2.1 := by
                linarith only [hloc.2.2.2.1, hh.1]
              exact hoff.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hs p).le)
        · have hsmall : c (w p.2.1) / 100 < 1 / 64 := by
            exact (div_le_div_of_nonneg_right hloc.2.2.1
              (by norm_num : (0 : ℝ) ≤ 100)).trans_lt (by norm_num [τ])
          have hpo : dist p.2.1 o < 1 := (hparent p).1
          have hoa : dist o a < 1 := by simpa only [mem_ball, dist_comm] using ha
          have hwp : dist (w p.2.1) p.2.1 ≤ c (w p.2.1) / 100 := by
            simpa only [dist_comm] using hloc.2.2.2.1
          have htri := (dist_triangle (w p.2.1) p.2.1 a).trans
            (add_le_add le_rfl (dist_triangle p.2.1 o a))
          change dist (w p.2.1) a < 129 / 64
          linarith only [htri, hsmall, hpo, hoa, hwp]
      have hparentTotal : (∑' p : P, ENNReal.ofReal (s p.2.1) ^ k) ≤
          ENNReal.ofReal (H (50 / ρlow)) + ENNReal.ofReal (H 400) := by
        have hsplit :
            (∑' p : Low, ENNReal.ofReal (s p.1.2.1) ^ k) +
              (∑' p : ↥(Lowᶜ), ENNReal.ofReal (s p.1.2.1) ^ k) =
                ∑' p : P, ENNReal.ofReal (s p.2.1) ^ k :=
          ENNReal.summable.tsum_add_tsum_compl
            (f := fun p : P => ENNReal.ofReal (s p.2.1) ^ k) ENNReal.summable
        rw [← hsplit]
        exact add_le_add hBL hBH
      refine ⟨w, s, J, ?_, hJ, hcover, B, E, Fset, ?_, hcount, hlabels,
        hgeometry, hparentTotal, ?_, ?_, ?_, ?_⟩
      · intro y hy
        obtain ⟨hw, hcpos, hccap, hoff, hspos, hscap, hsource, _⟩ := hlocal y hy
        exact ⟨hw, hcpos, hccap, hoff, hspos, hscap, hsource⟩
      · intro p
        obtain ⟨hQ, hcard, hBEF, hEF, hcov, hbsym, hegap, hfsource⟩ := hpieces p
        refine ⟨hQ, hcard, hBEF, hEF, hcov, ?_, ?_, hfsource⟩
        · intro z hz
          refine ⟨hbsym z hz, ?_⟩
          have hzparent : dist z p.2.1 < s p.2.1 :=
            hQ (Finset.mem_union_left (E p ∪ Fset p) hz)
          have hpo : dist p.2.1 o < 1 := (hparent p).1
          have hscap : s p.2.1 ≤ 1 / 2 :=
            (hlocal p.2.1 (hparent p)).2.2.2.2.2.1
          intro v hv
          have hvz : dist v z < 4 * s p.2.1 := hv
          have htri := (dist_triangle v z o).trans
            (add_le_add le_rfl (dist_triangle z p.2.1 o))
          change dist v o < 20
          linarith only [htri, hzparent, hpo, hscap, hvz]
        · intro z hz
          exact ⟨(hegap z hz).1,
            ((hegap z hz).2).trans_le (sub_le_sub_left hξlocal M)⟩
      · exact hbcontent.trans (mul_le_mul' (pow_le_pow_right₀ (by norm_num) hkd.le) le_rfl)
      · exact hecontent
      · exact (hfcontent.trans_lt (hreserve _ le_rfl)).trans
          ((ENNReal.ofReal_lt_ofReal_iff hν).mpr (half_lt_self hν))
      · intro I z t hdisj hwindow hmeet
        let cn := fun v => cv ((2 : ℝ) • v) / 2
        let U : ℝ≥0 := 2 * 3200 ^ k
        have hc_eq (v : EuclideanSpace ℝ (Fin d)) :
            4 * cn ((1 / 4 : ℝ) • (v - a)) = c v := by
          dsimp only [cn, c]
          rw [smul_smul, show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
          ring
        have hupper' : ∀ v ∈ range (D.limitMap hF) ∩
            ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64),
            ∀ r : ℝ, 0 < r → r ≤ r₀ →
            (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
              (range (D.limitMap hF) ∩ ball v r) ≤
                (U : ℝ≥0∞) * ENNReal.ofReal r ^ k := by
          intro v hv r hr hr0
          have hh := hupperK v hv.1 hv.2 r hr hr0
          simpa only [U, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat,
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3200),
            ENNReal.ofReal_ofNat, mul_pow, mul_assoc] using hh
        have hpack :=
          D.tsum_pow_le_of_tests_meet_fourfold_zero_carrier_union_parent_markers
            hF hreg U hr₀ hupper' o a ha
            (fun p : P => p.2.1) (fun p : P => w p.2.1) (fun p : P => s p.2.1)
            (fun p : P => B p ∪ (E p ∪ Fset p)) Ninv hs
            (fun p => (hpieces p).1) (fun p => (hpieces p).2.1)
            hCoff (fun p => (hgeometry p).1) (fun p => (hgeometry p).2)
            z t hdisj hwindow (by
              intro i
              obtain ⟨v, hv, hzero | hmarker⟩ := hmeet i
              · refine ⟨v, hv, Or.inl ⟨hzero.1, ?_⟩⟩
                change 4 * cn ((1 / 4 : ℝ) • (v - a)) = 0
                rw [hc_eq]
                exact hzero.2
              · exact ⟨v, hv, Or.inr hmarker⟩)
        have hpack' : (∑' i, ENNReal.ofReal (t i) ^ k) ≤
            ((51200 : ℝ≥0∞) ^ k + (819200 : ℝ≥0∞) ^ k) *
              (ENNReal.ofReal ((1 + 4 * (33 / 64 : ℝ) / r₀) ^ d) *
                (2 * (3200 : ℝ≥0∞) ^ k) * ENNReal.ofReal r₀ ^ k) +
              (Ninv : ℝ≥0∞) * ENNReal.ofReal (2 * (16 * (Coff + 1)) + 1) ^ k *
                ∑' p : P, ENNReal.ofReal (s p.2.1) ^ k := by
          simpa only [finrank_euclideanSpace_fin, U, ENNReal.coe_mul,
            ENNReal.coe_pow, ENNReal.coe_ofNat] using hpack
        have hcharged :
            (Ninv : ℝ≥0∞) * ENNReal.ofReal (2 * (16 * (Coff + 1)) + 1) ^ k *
              (∑' p : P, ENNReal.ofReal (s p.2.1) ^ k) ≤
            (Ninv : ℝ≥0∞) * ENNReal.ofReal (2 * (16 * (Coff + 1)) + 1) ^ k *
              (ENNReal.ofReal (H (50 / ρlow)) + ENNReal.ofReal (H 400)) :=
          mul_le_mul' le_rfl hparentTotal
        exact hpack'.trans ((add_le_add le_rfl hcharged).trans
            (terminal_marker_content_le_rank_uniform hkd.le hr₀.le hr₀1 Ninv
              hCoff (hH (50 / ρlow)).le (hH 400).le))
  · left
    obtain ⟨r, hr, hr32, E, F, hdisj, hcenters, hcover, hsource, hgap, he, hf, hpack⟩ := hcover
    refine ⟨r, hr, hr32, E, F, hdisj, hcenters, hcover, hsource, ?_, he,
      hf.trans (half_lt_self hν), hpack⟩
    intro z hz
    exact (hgap z hz).trans_le (sub_le_sub_left hξinitial M)

open Classical in
/-- Retain the original public contract on the same construction. -/
theorem exists_fixed_cutoff_bounds_original_source_first_gram_terminal_cover_assigned
    (d : ℕ) (hd : 0 < d) :
    ∃ M₁ M₂ : ℝ≥0, ∀ (Λ : ℝ), 0 ≤ Λ →
      ∀ {δann εann ζ ν : ℝ}, 0 < δann → 0 < εann → 0 < ζ → 0 < ν →
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    let r₀ : ℝ := (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128
    let H : ℝ → ℝ := fun A => (5 : ℝ) ^ d *
      ((80000 : ℝ) ^ d * (1 + (1 + 10 * (A + 1) ^ 2) ^ d) *
        (1 + 4 * (33 / 64 : ℝ) / r₀) ^ d * (2 * (3200 : ℝ) ^ d))
    let ηlocal := ν / (2 * (H 400 + 1))
    ∃ α C_local : ℝ, ∃ Ncolor : ℕ, ∃ g η h ξ C b ξ_local Cmarker : ℝ,
      0 < α ∧ α ≤ 1 / 32 ∧ 0 < C_local ∧ Ncolor ≤ 5 ^ d ∧
      0 < g ∧ 0 < η ∧ 0 < h ∧ 0 < ξ ∧ 0 < C ∧
      0 < b ∧ b ≤ g / 2 ∧ 0 < ξ_local ∧ 0 < Cmarker ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)),
      IsDomainStationary hu →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ → ∀ k : ℕ, k < d →
      let M := sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1)
      (
        ∃ r > (0 : ℝ), r ≤ 1 / 32 ∧
          ∃ E F : Finset (EuclideanSpace ℝ (Fin d)),
            Disjoint E F ∧
            (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball o 1 ∧
            ball o 1 ⊆ ⋃ z ∈ E ∪ F, ball z r ∧
            (∀ z ∈ E ∪ F, ball z (20 * r) ⊆ ball o 20) ∧
            (∀ z ∈ E, sSup ((fun y => regularizedDirichletEnergy hu y (16 * r)) ''
              ball z r) < M - ξ) ∧
            (∑ _z ∈ E, r ^ k) ≤ C ∧ (∑ _z ∈ F, r ^ k) < ν ∧
            ∀ {I : Type*} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ)
              {R : ℝ}, 0 ≤ R →
              Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
              (∀ i, (ball (x i) (s i / 2) ∩
                (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d)))).Nonempty) →
              (∀ i, ball (x i) (s i) ⊆ ball o R) →
              ∑' i, ENNReal.ofReal (s i) ^ k ≤
                ENNReal.ofReal C * ENNReal.ofReal R ^ k
      ) ∨
        (∃ a ∈ ball o 1, ball o 1 ⊆ ball a 5 ∧
          IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 ∧
          (5 : ℝ) ^ k ≤ (5 : ℝ) ^ d) ∨
        (∃ (a : EuclideanSpace ℝ (Fin d))
          (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
          a ∈ ball o 1 ∧ Module.finrank ℝ P₀ = k ∧
          regularizedDirichletEnergy hu a 16 ≤ M ∧
          M - h ≤ regularizedDirichletEnergy hu a 1 ∧
          weakSymmetryEnergy hu P₀ a 4 < η ∧
          ¬ IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 ∧
          have hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
          have cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
            (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε₀ M)
            (P₀ : Set (EuclideanSpace ℝ (Fin d)))
          have Δ := Real.toNNReal ((10 : ℝ) ^ 13 *
            (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε₀) +
              16 * (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)))
          have q := fun x r => if cv x < r then r
            else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
          ∃ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
          ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
            (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
              (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
          ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
            (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) ≤ 1 / 1000 ∧
            (3 * (4 * (10 : ℝ) ^ 16) ^ d * (7 * g) +
              2 * (((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) +
                (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)) ^ 2) *
                ((4 / ((2 : ℝ) ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) *
                  ((2 : ℝ) ^ (2 - (d : ℝ)) * Λ))) < δann ∧
            (IsFiniteMeasure ((Measure.sphericalHausdorffMeasure k :
              Measure (EuclideanSpace ℝ (Fin d))).restrict
                (range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) ∧
            (∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
              ball x R ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) →
              (∫⁻ y in ball x R, ∫⁻ t in Icc (cv ((2 : ℝ) • y) / 2) (2 * R),
                Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
                  (fun z => cv ((2 : ℝ) • z) / 2)
                  (fun z s => (L ((2 : ℝ) • z) (2 * s)).map
                    (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)))
                  y t ((10 : ℝ) ^ 13) ^ 2
                    ∂(volume.withDensity (fun t : ℝ => ENNReal.ofReal t⁻¹))
                      ∂(Measure.sphericalHausdorffMeasure k :
                        Measure (EuclideanSpace ℝ (Fin d))).restrict
                          (range (D.limitMap hF) ∩
                            ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) < ∞) ∧
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) \
                  ⋃ j, range (f j)) = 0) ∧
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball o 1) \
                  ⋃ j, range (f j)) = 0) ∧
            (∀ x ∈ range (D.limitMap hF),
              x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (49 / 64) →
              ∀ R : ℝ, 0 < R →
                R ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128 →
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                (range (D.limitMap hF) ∩ ball x R) ≤
                  (2 : ℝ≥0∞) * ENNReal.ofReal (3200 * R) ^ k) ∧
            (∀ m : ℕ, 2 ≤ m →
              ∀ x ∈ D.finiteImage hF m, ‖x‖ < (25 / 32 : ℝ) →
              ∀ r : ℝ, 0 < r →
                r ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) * (25 / 32 - ‖x‖) →
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                (D.finiteImage hF m ∩ ball x r) ≤ 2 * ENNReal.ofReal (r ^ k)) ∧
            Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 ∧
            (have M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
             have k₀ : ℝ≥0 := 4 * (1 + 3 * M)
             have F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
             have B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
             have B₁ := F B₀
             have B₂ := F B₁
             ((B₂ * Δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δann / 200)) ∧
            weakSymmetryEnergy hu P₀ a 8 < g ∧
            (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) ∧
            (∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → cv x ≤ r →
              ∃ (z : EuclideanSpace ℝ (Fin d))
                (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
                windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
                    k g ε₀ M z (q x r) ∧ dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
                Module.finrank ℝ P = k ∧
                (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
                  (∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw P y) ≤
                    ∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw Q y) ∧
                w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < 7 * g ∧
                ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * ((10 : ℝ) ^ 16 * r) ^ 2 * g / ε₀ ∧
                w ∈ ball x r ∧
                (∀ y ∈ ball z ((10 : ℝ) ^ 16 * r / 2),
                  (ε₀ * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                      (24 * ((k : ℝ) + 1))) *
                    (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                      ((10 : ℝ) ^ 16 * r / 2) ^ 2) ≤
                    ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                      (regularizedDirichletEnergy hw y (4 * ((10 : ℝ) ^ 16 * r / 2)) -
                        regularizedDirichletEnergy hw y ((10 : ℝ) ^ 16 * r / 2))) ∧
                L x r = AffineSubspace.mk' w P) ∧
            have K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
            have c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
            have ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
            ∀ x ∈ K ∩ ball a 4,
              0 ≤ c x ∧ c x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
              (0 < c x →
                0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
                  regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) < ζ) ∧
              (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
                Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
                0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
                  regularizedDirichletEnergy hu x 8 - density < ζ) ∧
              ∀ r : ℝ, ρ x < r → r ≤ 4 →
                IsQuantitativelySymmetric hu k δann x r ∧
                  ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
                  ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                    Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                    hausdorffEDist (K ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                      ENNReal.ofReal (δann * r)) ∧
            let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
            let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
            let T := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
              dist y x ≤ min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100}
            let Λloc := (20 : ℝ) ^ ((d : ℝ) - 2) * (4 : ℝ) ^ (2 - (d : ℝ)) * Λ
            let ρlow := min (1 / 32 : ℝ) ((b / 2) / (8 * (Λloc + 1)))
            ∃ (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
              (s : EuclideanSpace ℝ (Fin d) → ℝ)
              (J : Fin Ncolor → Set (EuclideanSpace ℝ (Fin d))),
              (∀ y ∈ T, w y ∈ K ∧ 0 < c (w y) ∧
                c (w y) ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
                dist y (w y) ≤ c (w y) / 100 ∧ 0 < s y ∧ s y ≤ 1 / 2 ∧
                ball y (4 * s y) ⊆ ball o 20) ∧
              (∀ i, J i ⊆ T ∧ (J i).Countable ∧
                (J i).PairwiseDisjoint (fun y => closedBall y (s y / 2))) ∧
              (T ⊆ ⋃ i, ⋃ y ∈ J i, ball y (s y / 2)) ∧
              let P := Σ i : Fin Ncolor, {y // y ∈ J i}
              let Low := {p : P | s p.2.1 = (c (w p.2.1) / 50) * ρlow ∧
                ball p.2.1 (20 * s p.2.1) ⊆ ball o 20 ∧
                sSup ((fun z => regularizedDirichletEnergy hu z (16 * s p.2.1)) ''
                  ball p.2.1 (s p.2.1)) < M - b / 2}
              ∃ B E F : P → Finset (EuclideanSpace ℝ (Fin d)),
                let re := fun p : P => @ite ℝ (p ∈ Low) (Classical.propDecidable _)
                  (s p.2.1) (s p.2.1 * α)
                let Q := fun p : P => B p ∪ (E p ∪ F p)
                (∀ p : P,
                  (Q p : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball p.2.1 (s p.2.1) ∧
                  (Q p).card ≤ max 1 ⌈(C_local + ηlocal) / α ^ d⌉₊ ∧
                  Disjoint (B p) (E p ∪ F p) ∧ Disjoint (E p) (F p) ∧
                  ball p.2.1 (s p.2.1) ⊆
                    ((⋃ z ∈ B p, ball z (2 * s p.2.1)) ∪
                      (⋃ z ∈ E p, ball z (re p))) ∪
                        (⋃ z ∈ F p, ball z (s p.2.1 * α)) ∧
                  (∀ z ∈ B p,
                    IsQuantitativelySymmetric hu (k + 1) ε₀ z (2 * (2 * s p.2.1)) ∧
                      ball z (4 * s p.2.1) ⊆ ball o 20) ∧
                  (∀ z ∈ E p, ball z (20 * re p) ⊆ ball o 20 ∧
                    sSup ((fun v => regularizedDirichletEnergy hu v (16 * re p)) ''
                      ball z (re p)) < M - ξ) ∧
                  (∀ z ∈ F p, ball z (20 * (s p.2.1 * α)) ⊆ ball o 20)) ∧
                (⋃ p, (Q p : Set (EuclideanSpace ℝ (Fin d)))).Countable ∧
                Countable (Σ p : P, {z // z ∈ Q p}) ∧
                (∀ p : P, dist p.2.1 (w p.2.1) ≤
                  max 4 (1 / (2 * ρlow)) * s p.2.1 ∧
                  w p.2.1 ∈ K ∩ ball a (129 / 64)) ∧
                (∑' p : P, ENNReal.ofReal (s p.2.1) ^ k) ≤
                  ENNReal.ofReal (H (50 / ρlow)) + ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ B p, ENNReal.ofReal (2 * s p.2.1) ^ k) ≤
                  (2 : ℝ≥0∞) ^ d * ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ E p, ENNReal.ofReal (re p) ^ k) ≤
                  ENNReal.ofReal (H (50 / ρlow)) +
                    ENNReal.ofReal C_local * ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ F p, ENNReal.ofReal (s p.2.1 * α) ^ k) <
                  ENNReal.ofReal ν ∧
                ∀ {I : Type*} (z : I → EuclideanSpace ℝ (Fin d)) (t : I → ℝ),
                  Pairwise (fun i j => Disjoint (ball (z i) (t i)) (ball (z j) (t j))) →
                  (∀ i, ball (z i) (t i) ⊆ ball o 4) →
                  (∀ i, (ball (z i) (t i / 2) ∩
                    ((K ∩ ball o 1 ∩ {x | c x = 0}) ∪
                      ⋃ p : P, (Q p : Set (EuclideanSpace ℝ (Fin d))))).Nonempty) →
                  ∑' i, ENNReal.ofReal (t i) ^ k ≤ ENNReal.ofReal Cmarker) := by
  classical
  obtain ⟨M₁, M₂, hparameters⟩ :=
    exists_fixed_cutoff_bounds_original_source_first_gram_terminal_cover_full_rectifiable d hd
  refine ⟨M₁, M₂, ?_⟩
  intro Λ hΛ δann εann ζ ν hδann hεann hζ hν
  obtain ⟨α, C_local, Ncolor, g, η, h, ξ, C, b, ξ_local, Cmarker,
      hα, hα32, hC_local, hNcolor, hg, hη, hh, hξ, hC, hb, hbg,
      hξ_local, hCmarker, hcases⟩ := hparameters Λ hΛ hδann hεann hζ hν
  refine ⟨α, C_local, Ncolor, g, η, h, ξ, C, b, ξ_local, Cmarker,
    hα, hα32, hC_local, hNcolor, hg, hη, hh, hξ, hC, hb, hbg,
    hξ_local, hCmarker, ?_⟩
  intro n u o hu hstat henergy k hkd
  rcases hcases n u o hu hstat henergy k hkd with hcover | hhigher | hgram
  · exact Or.inl hcover
  · exact Or.inr (Or.inl hhigher)
  · obtain ⟨a, P₀, ha, hP₀, hupper, hnear, hscore, hhigh,
      L, hF, D, _hfullCover, hrest⟩ := hgram
    exact Or.inr (Or.inr ⟨a, P₀, ha, hP₀, hupper, hnear, hscore, hhigh,
      L, hF, D, hrest⟩)


open Classical in
/-- Forget only the two retained assigned-plane scalar bounds on the same
construction; the original public contract is unchanged. -/
theorem exists_fixed_cutoff_bounds_original_source_first_gram_terminal_cover_outer_mass
    (d : ℕ) (hd : 0 < d) :
    ∃ M₁ M₂ : ℝ≥0, ∀ (Λ : ℝ), 0 ≤ Λ →
      ∀ {δann εann ζ ν : ℝ}, 0 < δann → 0 < εann → 0 < ζ → 0 < ν →
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    let r₀ : ℝ := (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128
    let H : ℝ → ℝ := fun A => (5 : ℝ) ^ d *
      ((80000 : ℝ) ^ d * (1 + (1 + 10 * (A + 1) ^ 2) ^ d) *
        (1 + 4 * (33 / 64 : ℝ) / r₀) ^ d * (2 * (3200 : ℝ) ^ d))
    let ηlocal := ν / (2 * (H 400 + 1))
    ∃ α C_local : ℝ, ∃ Ncolor : ℕ, ∃ g η h ξ C b ξ_local Cmarker : ℝ,
      0 < α ∧ α ≤ 1 / 32 ∧ 0 < C_local ∧ Ncolor ≤ 5 ^ d ∧
      0 < g ∧ 0 < η ∧ 0 < h ∧ 0 < ξ ∧ 0 < C ∧
      0 < b ∧ b ≤ g / 2 ∧ 0 < ξ_local ∧ 0 < Cmarker ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)),
      IsDomainStationary hu →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ → ∀ k : ℕ, k < d →
      let M := sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1)
      (
        ∃ r > (0 : ℝ), r ≤ 1 / 32 ∧
          ∃ E F : Finset (EuclideanSpace ℝ (Fin d)),
            Disjoint E F ∧
            (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball o 1 ∧
            ball o 1 ⊆ ⋃ z ∈ E ∪ F, ball z r ∧
            (∀ z ∈ E ∪ F, ball z (20 * r) ⊆ ball o 20) ∧
            (∀ z ∈ E, sSup ((fun y => regularizedDirichletEnergy hu y (16 * r)) ''
              ball z r) < M - ξ) ∧
            (∑ _z ∈ E, r ^ k) ≤ C ∧ (∑ _z ∈ F, r ^ k) < ν ∧
            ∀ {I : Type*} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ)
              {R : ℝ}, 0 ≤ R →
              Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
              (∀ i, (ball (x i) (s i / 2) ∩
                (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d)))).Nonempty) →
              (∀ i, ball (x i) (s i) ⊆ ball o R) →
              ∑' i, ENNReal.ofReal (s i) ^ k ≤
                ENNReal.ofReal C * ENNReal.ofReal R ^ k
      ) ∨
        (∃ a ∈ ball o 1, ball o 1 ⊆ ball a 5 ∧
          IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 ∧
          (5 : ℝ) ^ k ≤ (5 : ℝ) ^ d) ∨
        (∃ (a : EuclideanSpace ℝ (Fin d))
          (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
          a ∈ ball o 1 ∧ Module.finrank ℝ P₀ = k ∧
          regularizedDirichletEnergy hu a 16 ≤ M ∧
          M - h ≤ regularizedDirichletEnergy hu a 1 ∧
          weakSymmetryEnergy hu P₀ a 4 < η ∧
          ¬ IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 ∧
          have hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
          have cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
            (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε₀ M)
            (P₀ : Set (EuclideanSpace ℝ (Fin d)))
          have Δ := Real.toNNReal ((10 : ℝ) ^ 13 *
            (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε₀) +
              16 * (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)))
          have q := fun x r => if cv x < r then r
            else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
          ∃ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
          ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
            (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
              (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
          ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
            (IsFiniteMeasure ((Measure.sphericalHausdorffMeasure k :
              Measure (EuclideanSpace ℝ (Fin d))).restrict
                (range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) ∧
            (∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
              ball x R ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) →
              (∫⁻ y in ball x R, ∫⁻ t in Icc (cv ((2 : ℝ) • y) / 2) (2 * R),
                Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
                  (fun z => cv ((2 : ℝ) • z) / 2)
                  (fun z s => (L ((2 : ℝ) • z) (2 * s)).map
                    (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)))
                  y t ((10 : ℝ) ^ 13) ^ 2
                    ∂(volume.withDensity (fun t : ℝ => ENNReal.ofReal t⁻¹))
                      ∂(Measure.sphericalHausdorffMeasure k :
                        Measure (EuclideanSpace ℝ (Fin d))).restrict
                          (range (D.limitMap hF) ∩
                            ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) < ∞) ∧
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) \
                  ⋃ j, range (f j)) = 0) ∧
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball o 1) \
                  ⋃ j, range (f j)) = 0) ∧
            (∀ x ∈ range (D.limitMap hF),
              x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (49 / 64) →
              ∀ R : ℝ, 0 < R →
                R ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128 →
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                (range (D.limitMap hF) ∩ ball x R) ≤
                  (2 : ℝ≥0∞) * ENNReal.ofReal (3200 * R) ^ k) ∧
            (∀ m : ℕ, 2 ≤ m →
              ∀ x ∈ D.finiteImage hF m, ‖x‖ < (25 / 32 : ℝ) →
              ∀ r : ℝ, 0 < r →
                r ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) * (25 / 32 - ‖x‖) →
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                (D.finiteImage hF m ∩ ball x r) ≤ 2 * ENNReal.ofReal (r ^ k)) ∧
            Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 ∧
            (have M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
             have k₀ : ℝ≥0 := 4 * (1 + 3 * M)
             have F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
             have B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
             have B₁ := F B₀
             have B₂ := F B₁
             ((B₂ * Δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δann / 200)) ∧
            weakSymmetryEnergy hu P₀ a 8 < g ∧
            (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) ∧
            (∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → cv x ≤ r →
              ∃ (z : EuclideanSpace ℝ (Fin d))
                (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
                windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
                    k g ε₀ M z (q x r) ∧ dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
                Module.finrank ℝ P = k ∧
                (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
                  (∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw P y) ≤
                    ∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw Q y) ∧
                w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < 7 * g ∧
                ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * ((10 : ℝ) ^ 16 * r) ^ 2 * g / ε₀ ∧
                w ∈ ball x r ∧
                (∀ y ∈ ball z ((10 : ℝ) ^ 16 * r / 2),
                  (ε₀ * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                      (24 * ((k : ℝ) + 1))) *
                    (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                      ((10 : ℝ) ^ 16 * r / 2) ^ 2) ≤
                    ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                      (regularizedDirichletEnergy hw y (4 * ((10 : ℝ) ^ 16 * r / 2)) -
                        regularizedDirichletEnergy hw y ((10 : ℝ) ^ 16 * r / 2))) ∧
                L x r = AffineSubspace.mk' w P) ∧
            have K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
            have c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
            have ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
            ∀ x ∈ K ∩ ball a 4,
              0 ≤ c x ∧ c x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
              (0 < c x →
                0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
                  regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) < ζ) ∧
              (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
                Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
                0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
                  regularizedDirichletEnergy hu x 8 - density < ζ) ∧
              ∀ r : ℝ, ρ x < r → r ≤ 4 →
                IsQuantitativelySymmetric hu k δann x r ∧
                  ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
                  ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                    Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                    hausdorffEDist (K ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                      ENNReal.ofReal (δann * r)) ∧
            let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
            let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
            let T := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
              dist y x ≤ min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100}
            let Λloc := (20 : ℝ) ^ ((d : ℝ) - 2) * (4 : ℝ) ^ (2 - (d : ℝ)) * Λ
            let ρlow := min (1 / 32 : ℝ) ((b / 2) / (8 * (Λloc + 1)))
            ∃ (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
              (s : EuclideanSpace ℝ (Fin d) → ℝ)
              (J : Fin Ncolor → Set (EuclideanSpace ℝ (Fin d))),
              (∀ y ∈ T, w y ∈ K ∧ 0 < c (w y) ∧
                c (w y) ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
                dist y (w y) ≤ c (w y) / 100 ∧ 0 < s y ∧ s y ≤ 1 / 2 ∧
                ball y (4 * s y) ⊆ ball o 20) ∧
              (∀ i, J i ⊆ T ∧ (J i).Countable ∧
                (J i).PairwiseDisjoint (fun y => closedBall y (s y / 2))) ∧
              (T ⊆ ⋃ i, ⋃ y ∈ J i, ball y (s y / 2)) ∧
              let P := Σ i : Fin Ncolor, {y // y ∈ J i}
              let Low := {p : P | s p.2.1 = (c (w p.2.1) / 50) * ρlow ∧
                ball p.2.1 (20 * s p.2.1) ⊆ ball o 20 ∧
                sSup ((fun z => regularizedDirichletEnergy hu z (16 * s p.2.1)) ''
                  ball p.2.1 (s p.2.1)) < M - b / 2}
              ∃ B E F : P → Finset (EuclideanSpace ℝ (Fin d)),
                let re := fun p : P => @ite ℝ (p ∈ Low) (Classical.propDecidable _)
                  (s p.2.1) (s p.2.1 * α)
                let Q := fun p : P => B p ∪ (E p ∪ F p)
                (∀ p : P,
                  (Q p : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball p.2.1 (s p.2.1) ∧
                  (Q p).card ≤ max 1 ⌈(C_local + ηlocal) / α ^ d⌉₊ ∧
                  Disjoint (B p) (E p ∪ F p) ∧ Disjoint (E p) (F p) ∧
                  ball p.2.1 (s p.2.1) ⊆
                    ((⋃ z ∈ B p, ball z (2 * s p.2.1)) ∪
                      (⋃ z ∈ E p, ball z (re p))) ∪
                        (⋃ z ∈ F p, ball z (s p.2.1 * α)) ∧
                  (∀ z ∈ B p,
                    IsQuantitativelySymmetric hu (k + 1) ε₀ z (2 * (2 * s p.2.1)) ∧
                      ball z (4 * s p.2.1) ⊆ ball o 20) ∧
                  (∀ z ∈ E p, ball z (20 * re p) ⊆ ball o 20 ∧
                    sSup ((fun v => regularizedDirichletEnergy hu v (16 * re p)) ''
                      ball z (re p)) < M - ξ) ∧
                  (∀ z ∈ F p, ball z (20 * (s p.2.1 * α)) ⊆ ball o 20)) ∧
                (⋃ p, (Q p : Set (EuclideanSpace ℝ (Fin d)))).Countable ∧
                Countable (Σ p : P, {z // z ∈ Q p}) ∧
                (∀ p : P, dist p.2.1 (w p.2.1) ≤
                  max 4 (1 / (2 * ρlow)) * s p.2.1 ∧
                  w p.2.1 ∈ K ∩ ball a (129 / 64)) ∧
                (∑' p : P, ENNReal.ofReal (s p.2.1) ^ k) ≤
                  ENNReal.ofReal (H (50 / ρlow)) + ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ B p, ENNReal.ofReal (2 * s p.2.1) ^ k) ≤
                  (2 : ℝ≥0∞) ^ d * ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ E p, ENNReal.ofReal (re p) ^ k) ≤
                  ENNReal.ofReal (H (50 / ρlow)) +
                    ENNReal.ofReal C_local * ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ F p, ENNReal.ofReal (s p.2.1 * α) ^ k) <
                  ENNReal.ofReal ν ∧
                ∀ {I : Type*} (z : I → EuclideanSpace ℝ (Fin d)) (t : I → ℝ),
                  Pairwise (fun i j => Disjoint (ball (z i) (t i)) (ball (z j) (t j))) →
                  (∀ i, ball (z i) (t i) ⊆ ball o 4) →
                  (∀ i, (ball (z i) (t i / 2) ∩
                    ((K ∩ ball o 1 ∩ {x | c x = 0}) ∪
                      ⋃ p : P, (Q p : Set (EuclideanSpace ℝ (Fin d))))).Nonempty) →
                  ∑' i, ENNReal.ofReal (t i) ^ k ≤ ENNReal.ofReal Cmarker) := by
  classical
  obtain ⟨M₁, M₂, hparameters⟩ :=
    exists_fixed_cutoff_bounds_original_source_first_gram_terminal_cover_assigned d hd
  refine ⟨M₁, M₂, ?_⟩
  intro Λ hΛ δann εann ζ ν hδann hεann hζ hν
  obtain ⟨α, C_local, Ncolor, g, η, h, ξ, C, b, ξ_local, Cmarker,
      hα, hα32, hC_local, hNcolor, hg, hη, hh, hξ, hC, hb, hbg,
      hξ_local, hCmarker, hcases⟩ := hparameters Λ hΛ hδann hεann hζ hν
  refine ⟨α, C_local, Ncolor, g, η, h, ξ, C, b, ξ_local, Cmarker,
    hα, hα32, hC_local, hNcolor, hg, hη, hh, hξ, hC, hb, hbg,
    hξ_local, hCmarker, ?_⟩
  intro n u o hu hstat henergy k hkd
  rcases hcases n u o hu hstat henergy k hkd with hcover | hhigher | hgram
  · exact Or.inl hcover
  · exact Or.inr (Or.inl hhigher)
  · obtain ⟨a, P₀, ha, hP₀, hupper, hnear, hscore, hhigh,
      L, hF, D, _halpha, _hplane, hrest⟩ := hgram
    exact Or.inr (Or.inr ⟨a, P₀, ha, hP₀, hupper, hnear, hscore, hhigh,
      L, hF, D, hrest⟩)


/-- The original mass windows follow by restriction on the same construction. -/
theorem exists_fixed_cutoff_bounds_original_source_first_gram_terminal_cover
    (d : ℕ) (hd : 0 < d) :
    ∃ M₁ M₂ : ℝ≥0, ∀ (Λ : ℝ), 0 ≤ Λ →
      ∀ {δann εann ζ ν : ℝ}, 0 < δann → 0 < εann → 0 < ζ → 0 < ν →
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    let r₀ : ℝ := (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128
    let H : ℝ → ℝ := fun A => (5 : ℝ) ^ d *
      ((80000 : ℝ) ^ d * (1 + (1 + 10 * (A + 1) ^ 2) ^ d) *
        (1 + 4 * (33 / 64 : ℝ) / r₀) ^ d * (2 * (3200 : ℝ) ^ d))
    let ηlocal := ν / (2 * (H 400 + 1))
    ∃ α C_local : ℝ, ∃ Ncolor : ℕ, ∃ g η h ξ C b ξ_local Cmarker : ℝ,
      0 < α ∧ α ≤ 1 / 32 ∧ 0 < C_local ∧ Ncolor ≤ 5 ^ d ∧
      0 < g ∧ 0 < η ∧ 0 < h ∧ 0 < ξ ∧ 0 < C ∧
      0 < b ∧ b ≤ g / 2 ∧ 0 < ξ_local ∧ 0 < Cmarker ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)),
      IsDomainStationary hu →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ → ∀ k : ℕ, k < d →
      let M := sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1)
      (
        ∃ r > (0 : ℝ), r ≤ 1 / 32 ∧
          ∃ E F : Finset (EuclideanSpace ℝ (Fin d)),
            Disjoint E F ∧
            (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball o 1 ∧
            ball o 1 ⊆ ⋃ z ∈ E ∪ F, ball z r ∧
            (∀ z ∈ E ∪ F, ball z (20 * r) ⊆ ball o 20) ∧
            (∀ z ∈ E, sSup ((fun y => regularizedDirichletEnergy hu y (16 * r)) ''
              ball z r) < M - ξ) ∧
            (∑ _z ∈ E, r ^ k) ≤ C ∧ (∑ _z ∈ F, r ^ k) < ν ∧
            ∀ {I : Type*} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ)
              {R : ℝ}, 0 ≤ R →
              Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
              (∀ i, (ball (x i) (s i / 2) ∩
                (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d)))).Nonempty) →
              (∀ i, ball (x i) (s i) ⊆ ball o R) →
              ∑' i, ENNReal.ofReal (s i) ^ k ≤
                ENNReal.ofReal C * ENNReal.ofReal R ^ k
      ) ∨
        (∃ a ∈ ball o 1, ball o 1 ⊆ ball a 5 ∧
          IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 ∧
          (5 : ℝ) ^ k ≤ (5 : ℝ) ^ d) ∨
        (∃ (a : EuclideanSpace ℝ (Fin d))
          (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
          a ∈ ball o 1 ∧ Module.finrank ℝ P₀ = k ∧
          regularizedDirichletEnergy hu a 16 ≤ M ∧
          M - h ≤ regularizedDirichletEnergy hu a 1 ∧
          weakSymmetryEnergy hu P₀ a 4 < η ∧
          ¬ IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 ∧
          have hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
          have cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
            (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε₀ M)
            (P₀ : Set (EuclideanSpace ℝ (Fin d)))
          have Δ := Real.toNNReal ((10 : ℝ) ^ 13 *
            (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε₀) +
              16 * (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)))
          have q := fun x r => if cv x < r then r
            else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
          ∃ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
          ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
            (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
              (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
          ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
            (IsFiniteMeasure ((Measure.sphericalHausdorffMeasure k :
              Measure (EuclideanSpace ℝ (Fin d))).restrict
                (range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) ∧
            (∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
              ball x R ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) →
              (∫⁻ y in ball x R, ∫⁻ t in Icc (cv ((2 : ℝ) • y) / 2) (2 * R),
                Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
                  (fun z => cv ((2 : ℝ) • z) / 2)
                  (fun z s => (L ((2 : ℝ) • z) (2 * s)).map
                    (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)))
                  y t ((10 : ℝ) ^ 13) ^ 2
                    ∂(volume.withDensity (fun t : ℝ => ENNReal.ofReal t⁻¹))
                      ∂(Measure.sphericalHausdorffMeasure k :
                        Measure (EuclideanSpace ℝ (Fin d))).restrict
                          (range (D.limitMap hF) ∩
                            ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) < ∞) ∧
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) \
                  ⋃ j, range (f j)) = 0) ∧
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball o 1) \
                  ⋃ j, range (f j)) = 0) ∧
            (∀ x ∈ range (D.limitMap hF),
              x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64) →
              ∀ R : ℝ, 0 < R →
                R ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128 →
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                (range (D.limitMap hF) ∩ ball x R) ≤
                  (2 : ℝ≥0∞) * ENNReal.ofReal (3200 * R) ^ k) ∧
            (∀ m : ℕ, 2 ≤ m →
              ∀ x ∈ D.finiteImage hF m, ‖x‖ < (17 / 32 : ℝ) →
              ∀ r : ℝ, 0 < r →
                r ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) * (17 / 32 - ‖x‖) →
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                (D.finiteImage hF m ∩ ball x r) ≤ 2 * ENNReal.ofReal (r ^ k)) ∧
            Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 ∧
            (have M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
             have k₀ : ℝ≥0 := 4 * (1 + 3 * M)
             have F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
             have B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
             have B₁ := F B₀
             have B₂ := F B₁
             ((B₂ * Δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δann / 200)) ∧
            weakSymmetryEnergy hu P₀ a 8 < g ∧
            (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) ∧
            (∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → cv x ≤ r →
              ∃ (z : EuclideanSpace ℝ (Fin d))
                (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
                windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
                    k g ε₀ M z (q x r) ∧ dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
                Module.finrank ℝ P = k ∧
                (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
                  (∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw P y) ≤
                    ∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw Q y) ∧
                w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < 7 * g ∧
                ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * ((10 : ℝ) ^ 16 * r) ^ 2 * g / ε₀ ∧
                w ∈ ball x r ∧
                (∀ y ∈ ball z ((10 : ℝ) ^ 16 * r / 2),
                  (ε₀ * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                      (24 * ((k : ℝ) + 1))) *
                    (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                      ((10 : ℝ) ^ 16 * r / 2) ^ 2) ≤
                    ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                      (regularizedDirichletEnergy hw y (4 * ((10 : ℝ) ^ 16 * r / 2)) -
                        regularizedDirichletEnergy hw y ((10 : ℝ) ^ 16 * r / 2))) ∧
                L x r = AffineSubspace.mk' w P) ∧
            have K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
            have c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
            have ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
            ∀ x ∈ K ∩ ball a 4,
              0 ≤ c x ∧ c x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
              (0 < c x →
                0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
                  regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) < ζ) ∧
              (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
                Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
                0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
                  regularizedDirichletEnergy hu x 8 - density < ζ) ∧
              ∀ r : ℝ, ρ x < r → r ≤ 4 →
                IsQuantitativelySymmetric hu k δann x r ∧
                  ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
                  ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                    Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                    hausdorffEDist (K ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                      ENNReal.ofReal (δann * r)) ∧
            let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
            let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
            let T := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
              dist y x ≤ min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100}
            let Λloc := (20 : ℝ) ^ ((d : ℝ) - 2) * (4 : ℝ) ^ (2 - (d : ℝ)) * Λ
            let ρlow := min (1 / 32 : ℝ) ((b / 2) / (8 * (Λloc + 1)))
            ∃ (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
              (s : EuclideanSpace ℝ (Fin d) → ℝ)
              (J : Fin Ncolor → Set (EuclideanSpace ℝ (Fin d))),
              (∀ y ∈ T, w y ∈ K ∧ 0 < c (w y) ∧
                c (w y) ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
                dist y (w y) ≤ c (w y) / 100 ∧ 0 < s y ∧ s y ≤ 1 / 2 ∧
                ball y (4 * s y) ⊆ ball o 20) ∧
              (∀ i, J i ⊆ T ∧ (J i).Countable ∧
                (J i).PairwiseDisjoint (fun y => closedBall y (s y / 2))) ∧
              (T ⊆ ⋃ i, ⋃ y ∈ J i, ball y (s y / 2)) ∧
              let P := Σ i : Fin Ncolor, {y // y ∈ J i}
              let Low := {p : P | s p.2.1 = (c (w p.2.1) / 50) * ρlow ∧
                ball p.2.1 (20 * s p.2.1) ⊆ ball o 20 ∧
                sSup ((fun z => regularizedDirichletEnergy hu z (16 * s p.2.1)) ''
                  ball p.2.1 (s p.2.1)) < M - b / 2}
              ∃ B E F : P → Finset (EuclideanSpace ℝ (Fin d)),
                let re := fun p : P => @ite ℝ (p ∈ Low) (Classical.propDecidable _)
                  (s p.2.1) (s p.2.1 * α)
                let Q := fun p : P => B p ∪ (E p ∪ F p)
                (∀ p : P,
                  (Q p : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball p.2.1 (s p.2.1) ∧
                  (Q p).card ≤ max 1 ⌈(C_local + ηlocal) / α ^ d⌉₊ ∧
                  Disjoint (B p) (E p ∪ F p) ∧ Disjoint (E p) (F p) ∧
                  ball p.2.1 (s p.2.1) ⊆
                    ((⋃ z ∈ B p, ball z (2 * s p.2.1)) ∪
                      (⋃ z ∈ E p, ball z (re p))) ∪
                        (⋃ z ∈ F p, ball z (s p.2.1 * α)) ∧
                  (∀ z ∈ B p,
                    IsQuantitativelySymmetric hu (k + 1) ε₀ z (2 * (2 * s p.2.1)) ∧
                      ball z (4 * s p.2.1) ⊆ ball o 20) ∧
                  (∀ z ∈ E p, ball z (20 * re p) ⊆ ball o 20 ∧
                    sSup ((fun v => regularizedDirichletEnergy hu v (16 * re p)) ''
                      ball z (re p)) < M - ξ) ∧
                  (∀ z ∈ F p, ball z (20 * (s p.2.1 * α)) ⊆ ball o 20)) ∧
                (⋃ p, (Q p : Set (EuclideanSpace ℝ (Fin d)))).Countable ∧
                Countable (Σ p : P, {z // z ∈ Q p}) ∧
                (∀ p : P, dist p.2.1 (w p.2.1) ≤
                  max 4 (1 / (2 * ρlow)) * s p.2.1 ∧
                  w p.2.1 ∈ K ∩ ball a (129 / 64)) ∧
                (∑' p : P, ENNReal.ofReal (s p.2.1) ^ k) ≤
                  ENNReal.ofReal (H (50 / ρlow)) + ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ B p, ENNReal.ofReal (2 * s p.2.1) ^ k) ≤
                  (2 : ℝ≥0∞) ^ d * ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ E p, ENNReal.ofReal (re p) ^ k) ≤
                  ENNReal.ofReal (H (50 / ρlow)) +
                    ENNReal.ofReal C_local * ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ F p, ENNReal.ofReal (s p.2.1 * α) ^ k) <
                  ENNReal.ofReal ν ∧
                ∀ {I : Type*} (z : I → EuclideanSpace ℝ (Fin d)) (t : I → ℝ),
                  Pairwise (fun i j => Disjoint (ball (z i) (t i)) (ball (z j) (t j))) →
                  (∀ i, ball (z i) (t i) ⊆ ball o 4) →
                  (∀ i, (ball (z i) (t i / 2) ∩
                    ((K ∩ ball o 1 ∩ {x | c x = 0}) ∪
                      ⋃ p : P, (Q p : Set (EuclideanSpace ℝ (Fin d))))).Nonempty) →
                  ∑' i, ENNReal.ofReal (t i) ^ k ≤ ENNReal.ofReal Cmarker) := by
  obtain ⟨M₁, M₂, hparameters⟩ :=
    exists_fixed_cutoff_bounds_original_source_first_gram_terminal_cover_outer_mass d hd
  refine ⟨M₁, M₂, ?_⟩
  intro Λ hΛ δann εann ζ ν hδann hεann hζ hν
  obtain ⟨α, C_local, Ncolor, g, η, h, ξ, C, b, ξ_local, Cmarker,
      hα, hα32, hC_local, hNcolor, hg, hη, hh, hξ, hC, hb, hbg,
      hξ_local, hCmarker, hcases⟩ := hparameters Λ hΛ hδann hεann hζ hν
  refine ⟨α, C_local, Ncolor, g, η, h, ξ, C, b, ξ_local, Cmarker,
    hα, hα32, hC_local, hNcolor, hg, hη, hh, hξ, hC, hb, hbg,
    hξ_local, hCmarker, ?_⟩
  intro n u o hu hstat henergy k hkd
  rcases hcases n u o hu hstat henergy k hkd with hcover | hhigher | hgram
  · exact Or.inl hcover
  · exact Or.inr (Or.inl hhigher)
  · obtain ⟨a, P₀, ha, hP₀, hupper, hnear, hscore, hhigh,
      L, hF, D, hdata, hterminal⟩ := hgram
    right
    right
    refine ⟨a, P₀, ha, hP₀, hupper, hnear, hscore, hhigh,
      L, hF, D, ?_, hterminal⟩
    rcases hdata with
      ⟨hfiniteMeasure, hlocal, hcover, hphysical, hlimit, hinterior, hrest⟩
    refine ⟨hfiniteMeasure, hlocal, hcover, hphysical, ?_, ?_, hrest⟩
    · intro x hx hxb R hR hRcap
      exact hlimit x hx (ball_subset_ball (by norm_num) hxb) R hR hRcap
    · intro m hm x hx hxnorm r hr hrad
      apply hinterior m hm x hx (by linarith only [hxnorm]) r hr
      exact hrad.trans (mul_le_mul_of_nonneg_left (by linarith :
        (17 / 32 : ℝ) - ‖x‖ ≤ 25 / 32 - ‖x‖) (by positivity))

end DeGiorgi
end
