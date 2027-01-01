/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOffDiagonalKernelActionWeight
import Mathlib.Topology.UnitInterval

/-! # Propagating one ordinary-kernel lower bound through a finite chain of physical charts -/
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- Local comparisons on a compact band concatenate even when the chart used for
the comparison varies with the age. No bound on the number of charts enters. -/
theorem closedAction_le_of_local_band_comparisons {Y : Type*} [Preorder Y] (f : ℝ → Y)
    {a b : ℝ} (ab : a ≤ b)
    (localComparison : ∀ r ∈ Icc a b, ∃ U : Set ℝ, IsOpen U ∧ r ∈ U ∧
      MonotoneOn f (Icc a b ∩ U)) : f a ≤ f b := by
  choose U op mem compares using localComparison
  let C (r : Icc a b) : Set (Icc a b) := Subtype.val ⁻¹' U r r.property
  have cover : univ ⊆ ⋃ r : Icc a b, C r := fun r _ => mem_iUnion.mpr ⟨r,mem r r.property⟩
  obtain ⟨τ,first,mono,⟨m,last⟩,steps⟩ := exists_monotone_Icc_subset_open_cover_Icc ab
    (fun r : Icc a b => (op r r.property).preimage continuous_subtype_val) cover
  have side (j : ℕ) : f (τ j) ≤ f (τ (j+1)) := by
    obtain ⟨r,subset⟩ := steps j
    have le := mono (Nat.le_succ j)
    exact compares r r.property ⟨(τ j).property,subset (left_mem_Icc.mpr le)⟩
      ⟨(τ (j+1)).property,subset (right_mem_Icc.mpr le)⟩ le
  have all := monotone_nat_of_le_succ side
  simpa only [first,last m le_rfl] using all (Nat.zero_le m)

/-- For a nonnegative ordinary density, the bound by the action-one profile is
equivalent to the exact Gaussian lower bound. This also treats zero densities. -/
theorem one_le_closedOrdinaryKernelActionWeight_iff (n C : ℝ) {r k : ℝ}
    (pos : 0 < r) (nn : 0 ≤ k) :
    1 ≤ closedOrdinaryKernelActionWeight n C r k ↔
      Real.exp (-(C*r/3) - n/2 * Real.log (4*Real.pi*r)) ≤ k := by
  rcases nn.eq_or_lt with eq | hk
  · subst k
    simp only [closedOrdinaryKernelActionWeight,Real.zero_rpow (Real.sqrt_pos.mpr pos).ne',
      zero_mul,not_le.mpr zero_lt_one,not_le.mpr (Real.exp_pos _)]
  · rw [closedOrdinaryKernelActionWeight_eq_exp n C r hk,← Real.exp_zero,
      Real.exp_le_exp,← Real.log_le_log_iff (Real.exp_pos _) hk,Real.log_exp]
    have sq := Real.sqrt_pos.mpr pos
    constructor
    · intro bound
      have val : -Real.log k - n/2*Real.log (4*Real.pi*r) - C*r/3 ≤ 0 :=
        nonpos_of_mul_nonpos_right (by linarith only [bound]) sq
      linarith only [val]
    · intro bound
      have val : -Real.log k - n/2*Real.log (4*Real.pi*r) - C*r/3 ≤ 0 := by
        linarith only [bound]
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos sq.le val)

/-- One short positive-age lower bound from the pole chart and local off-diagonal
comparisons over the rest of the path give the same constant at the far endpoint. -/
theorem closedKernel_lower_across_local_action_charts (n C : ℝ) (k : ℝ → ℝ) {a b : ℝ}
    (pos : 0 < a) (ab : a ≤ b) (nn : ∀ r ∈ Icc a b, 0 ≤ k r)
    (initial : Real.exp (-(C * a / 3) - n / 2 * Real.log (4 * Real.pi * a)) ≤ k a)
    (localComparison : ∀ r ∈ Icc a b, ∃ U : Set ℝ, IsOpen U ∧ r ∈ U ∧
      MonotoneOn (fun s => closedOrdinaryKernelActionWeight n C s (k s)) (Icc a b ∩ U)) :
    Real.exp (-(C*b/3) - n/2 * Real.log (4*Real.pi*b)) ≤ k b := by
  apply (one_le_closedOrdinaryKernelActionWeight_iff n C (pos.trans_le ab)
    (nn b (right_mem_Icc.mpr ab))).mp
  exact ((one_le_closedOrdinaryKernelActionWeight_iff n C pos (nn a (left_mem_Icc.mpr ab))).mpr
    initial).trans (closedAction_le_of_local_band_comparisons _ ab localComparison)

end RicciFlow.VolumeDichotomy
