/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.SectionVolume

/-! # Bounds on the regular part of a resolution -/

open Filter Set Real Topology

namespace MeasureTheory

variable {Z X : Type*} [TopologicalSpace Z] [TopologicalSpace X]
  {d : ℕ} {κ : X → Z} {b : Z → ℝ} {ρ : Fin d → Z → ℝ} {a : Fin d → ℝ}

/-- A lift to the complement of the divisor. On a product this can
be the spatial projection followed by the lift. -/
structure IsRegularLift (κ : X → Z) (ρ : Fin d → Z → ℝ) : Prop where
  continuous : Continuous κ
  away : ∀ i x, 0 < ρ i (κ x)

/-- Upper bounds hold everywhere. Positive lower bounds are local on
the regular locus, obtained by taking the minimum of the logarithms. -/
theorem IsRegularLift.section_bounds [CompactSpace Z] (lift : IsRegularLift κ ρ)
    (data : HasDivisorWeights b ρ a) {K : Set X} (ck : IsCompact K) :
    ∃ M m : ℝ, 0 < m ∧ (∀ i x, ρ i (κ x) ∈ Icc 0 M) ∧
      ∀ i, ∀ x ∈ K, m ≤ ρ i (κ x) := by
  choose B hb using fun i => (isCompact_range (data.sections i)).bddAbove
  obtain ⟨M, hm⟩ := (finite_range B).bddAbove
  have cont (i) := ((data.sections i).comp lift.continuous).log
    (fun x => (lift.away i x).ne')
  choose L hl using fun i => ck.bddBelow_image (cont i).continuousOn
  obtain ⟨l, he⟩ := (finite_range L).bddBelow
  refine ⟨M, exp l, exp_pos _, fun i x => ⟨data.nonnegative _ _,
    (hb i (mem_range_self (κ x))).trans (hm (mem_range_self i))⟩, ?_⟩
  intro i x hx
  exact (le_log_iff_exp_le (lift.away i x)).mp
    ((he (mem_range_self i)).trans (hl i (mem_image_of_mem _ hx)))

/-- Joint continuity down to parameter zero holds above regular points.
The factor v converts the smooth resolution volume to local coordinates. -/
theorem IsRegularLift.log_volume (lift : IsRegularLift κ ρ)
    (data : HasDivisorWeights b ρ a) {v : X → ℝ} (cv : Continuous v) (pv : ∀ x, 0 < v x) :
    ContinuousOn (fun p : X × ℝ => log (v p.1 * sectionVolume b ρ a p.2 (κ p.1)))
      (univ ×ˢ Icc 0 1) := by
  have ht (i : Fin d) (p : X × ℝ) (hp : p ∈ univ ×ˢ Icc 0 1) :
      0 < ρ i (κ p.1) + p.2 := add_pos_of_pos_of_nonneg (lift.away _ _) hp.2.1
  have cp := lift.continuous.comp (continuous_fst (Y := ℝ))
  refine ((cv.comp continuous_fst).continuousOn.mul ((data.continuous.comp cp).continuousOn.mul
    (continuousOn_finsetProd _ fun i _ =>
      (((data.sections i).comp cp).add continuous_snd).continuousOn.rpow_const
        fun p hp => Or.inl (ht i p hp).ne'))).log ?_
  exact fun p hp => (mul_pos (pv _) (mul_pos (data.positive _) (Finset.prod_pos
    fun i _ => rpow_pos_of_pos (ht i p hp) _))).ne'

end MeasureTheory
