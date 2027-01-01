/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ScalarWorldlineControl
import Mathlib.Topology.Order.Compact

/-! # Uniform scalar bounds on a compact slab of existing worldlines

The carrier indexes actual existing worldlines. No existence or surjectivity of
worldlines is inferred by this real-variable lemma. Bounds on every full slice
can be restricted to this carrier, and the genuine scalar ODE then gives one
uniform bound on the whole compact time slab.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- The scalar variation estimate with either order of the two times. -/
theorem scalar_worldline_variation_any_order {S : ℝ → ℝ} {a b C : ℝ}
    (_hab : a ≤ b) (hC : 0 ≤ C) (hc : ContinuousOn S (Icc a b))
    (hS : ∀ t ∈ Icc a b, 0 ≤ S t)
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ S t ∧ |deriv S t| ≤ C * (S t) ^ 2)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    |S t - S s| ≤ C * |t - s| * S s * S t := by
  have hsub {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
      |S v - S u| ≤ C * (v - u) * S u * S v :=
    scalar_worldline_variation huv hC
      (hc.mono (Icc_subset_Icc hu.1 hv.2))
      (fun r hr => hS r ⟨hu.1.trans hr.1, hr.2.trans hv.2⟩)
      (fun r hr => hd r ⟨hu.1.trans_lt hr.1, hr.2.trans_le hv.2⟩)
  rcases le_total s t with hst | hts
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hst)] using hsub hs ht hst
  · have h := hsub ht hs hts
    rw [abs_sub_comm, abs_of_nonpos (sub_nonpos.mpr hts)]
    convert h using 1; ring

/-- Uniform slice-wise bounds plus the actual scalar ODE give a bound on every
compact time slab, even when the slice bounds are not a locally bounded function
of time. All indexed worldlines must already exist throughout the slab. -/
theorem scalar_worldlines_bounded_on_compact_slab {X : Type*}
    (S : X → ℝ → ℝ) {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hc : ∀ x, ContinuousOn (S x) (Icc a b))
    (hS : ∀ x t, t ∈ Icc a b → 0 ≤ S x t)
    (hd : ∀ x t, t ∈ Ioo a b →
      DifferentiableAt ℝ (S x) t ∧ |deriv (S x) t| ≤ C * (S x t) ^ 2)
    (hslice : ∀ t ∈ Icc a b, ∃ K : ℝ, ∀ x, S x t ≤ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x t, t ∈ Icc a b → S x t ≤ B := by
  classical
  have hK : ∀ t : Icc a b, ∃ K : ℝ, 0 ≤ K ∧ ∀ x, S x t ≤ K := by
    intro t
    obtain ⟨K, hK⟩ := hslice t t.2
    exact ⟨max K 0, le_max_right _ _, fun x => (hK x).trans (le_max_left _ _)⟩
  choose K hKnonneg hKbound using hK
  let δ : Icc a b → ℝ := fun t => (2 * (C * K t + 1))⁻¹
  have hδ (t : Icc a b) : 0 < δ t := by
    dsimp [δ]
    exact inv_pos.mpr (mul_pos (by norm_num) (by linarith [mul_nonneg hC (hKnonneg t)]))
  let U : (t : ℝ) → t ∈ Icc a b → Set ℝ := fun t ht =>
    Ioo (t - δ ⟨t, ht⟩) (t + δ ⟨t, ht⟩)
  obtain ⟨T, hcover⟩ := isCompact_Icc.elim_nhds_subcover' U (by
    intro t ht
    exact Ioo_mem_nhds (by linarith [hδ ⟨t, ht⟩])
      (by linarith [hδ ⟨t, ht⟩]))
  refine ⟨∑ t ∈ T, 2 * K t,
    Finset.sum_nonneg (fun t _ => mul_nonneg (by norm_num) (hKnonneg t)), ?_⟩
  intro x t ht
  obtain ⟨s, hs, hts⟩ := mem_iUnion₂.mp (hcover ht)
  have hdist : |t - (s : ℝ)| ≤ δ s := by
    have hh := mem_Ioo.mp hts
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hfactor : C * |t - (s : ℝ)| * K s ≤ 1 / 2 := by
    have hle : C * |t - (s : ℝ)| * K s ≤ C * δ s * K s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdist hC) (hKnonneg s)
    apply hle.trans
    have hden : 0 < 2 * (C * K s + 1) := by
      linarith [mul_nonneg hC (hKnonneg s)]
    dsimp [δ]
    rw [← div_eq_mul_inv, div_mul_eq_mul_div]
    -- Put the positive denominator on the other side.
    apply (div_le_iff₀ hden).mpr
    nlinarith [mul_nonneg hC (hKnonneg s)]
  have hv := scalar_worldline_variation_any_order hab hC (hc x)
    (hS x) (hd x) s.2 ht
  have hprod : C * |t - (s : ℝ)| * S x s * S x t ≤ (1 / 2) * S x t := by
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hKbound s x)
        (mul_nonneg hC (abs_nonneg _))) (hS x t ht)).trans
    exact mul_le_mul_of_nonneg_right hfactor (hS x t ht)
  have hlocal : S x t ≤ 2 * K s := by
    have hh := (abs_le.mp hv).2
    linarith [hKbound s x]
  exact hlocal.trans (Finset.single_le_sum (f := fun j => 2 * K j)
    (fun j _ => mul_nonneg (by norm_num) (hKnonneg j)) hs)

end RicciFlow.VolumeDichotomy
