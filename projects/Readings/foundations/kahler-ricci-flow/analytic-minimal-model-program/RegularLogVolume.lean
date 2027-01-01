/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.RegularWeightLift

/-! # The regularized log volume on compact subsets of the regular locus -/

open Filter Set Real Topology

namespace MeasureTheory

variable {Z X : Type*} [TopologicalSpace Z] [TopologicalSpace X]
  {d : ℕ} {κ : X → Z} {b : Z → ℝ} {ρ : Fin d → Z → ℝ} {a : Fin d → ℝ}
  {δ : ℕ → ℝ} {v : X → ℝ}

/-- A common upper bound on a compact regular set, including the old
potential term in the exponential equation. -/
theorem IsRegularLift.upper (lift : IsRegularLift κ ρ) (data : HasDivisorWeights b ρ a)
    (cv : Continuous v) (pv : ∀ x, 0 < v x) {K : Set X} (ck : IsCompact K)
    (small : ∀ j, δ j ∈ Ioc 0 1) {old : ℕ → X → ℝ} {L h : ℝ}
    (bound : ∀ j x, |old j x| ≤ L) (hh : 0 < h) :
    ∃ G : ℝ, ∀ j, ∀ x ∈ K,
      log (v x * sectionVolume b ρ a (δ j) (κ x)) - old j x / (2 * h) ≤ G := by
  have cont := (lift.log_volume data cv pv).mono
    (prod_mono (subset_univ K) (Subset.refl _))
  obtain ⟨B, hb⟩ := (ck.prod isCompact_Icc).bddAbove_image cont
  refine ⟨B + L / (2 * h), fun j x hx => ?_⟩
  rw [sub_eq_add_neg, ← neg_div]
  exact add_le_add (hb (mem_image_of_mem _ (show (x, δ j) ∈ K ×ˢ Icc (0 : ℝ) 1 from
    ⟨hx, (small j).1.le, (small j).2⟩)))
    (div_le_div_of_nonneg_right ((neg_le_abs _).trans (bound j x)) (by positivity))

/-- At a regular point the logarithm converges without taking a
subsequence. This is used with the local determinant equation. -/
theorem IsRegularLift.limit (lift : IsRegularLift κ ρ) (data : HasDivisorWeights b ρ a)
    (cv : Continuous v) (pv : ∀ x, 0 < v x)
    (small : ∀ j, δ j ∈ Ioc 0 1) (lim : Tendsto δ atTop (𝓝 0)) (x : X) :
    Tendsto (fun j => log (v x * sectionVolume b ρ a (δ j) (κ x))) atTop
      (𝓝 (log (v x * sectionVolume b ρ a 0 (κ x)))) := by
  have mem : (x, (0 : ℝ)) ∈ univ ×ˢ Icc (0 : ℝ) 1 := ⟨mem_univ _, le_rfl, zero_le_one⟩
  exact ((lift.log_volume data cv pv) _ mem).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_const_nhds.prodMk_nhds lim,
      Eventually.of_forall fun j => ⟨mem_univ _, (small j).1.le, (small j).2⟩⟩)

end MeasureTheory
