import Continuation.DiracHeat.Analysis.EnergyHeat

/-! Positive-time compactness of the original energy heat
operator by factorization through its original compact energy resolvent.
The factorization preserves the original resolvent, eigenbasis and heat operator. -/
noncomputable section
open scoped NNReal

namespace Smoothability.HeatCompactness

/-- The resolvent-normalized heat weight is uniformly bounded at positive time. -/
theorem heatResolventWeight_bound {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) :
    (r + 1) * Real.exp (-r * t) ≤ 1 + t⁻¹ := by
  have he : Real.exp (-r * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) ht.le)
  have hp : (r * t) * Real.exp (-r * t) ≤ 1 := by
    have h := Real.mul_exp_neg_le_exp_neg_one (r * t)
    rw [← neg_mul] at h
    exact h.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hd : r * Real.exp (-r * t) ≤ t⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ ht).mpr
    calc
      (r * Real.exp (-r * t)) * t = (r * t) * Real.exp (-r * t) := by ring
      _ ≤ 1 := hp
  calc
    (r + 1) * Real.exp (-r * t) = r * Real.exp (-r * t) + Real.exp (-r * t) := by ring
    _ ≤ t⁻¹ + 1 := add_le_add hd he
    _ = 1 + t⁻¹ := add_comm _ _

end Smoothability.HeatCompactness

namespace ContinuousLinearMap
open RCLike

variable {𝕜 V H F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The actual positive-time heat map factors through its actual energy resolvent.
The bounded factor is constructed in the same original Hilbert eigenbasis. -/
theorem energyHeat_factor_resolvent (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i) (t : ℝ≥0) (ht : 0 < t) :
    ∃ B : H →L[𝕜] H, energyHeat i D h hc hd t = (energyResolvent i D h).comp B := by
  let b := energyEigenbasis i D h hc hd
  let r := energyEigenrate i D h
  let w : EnergyEigenmode i D h → 𝕜 := fun j =>
    (((r j + 1) * Real.exp (-r j * t) : ℝ) : 𝕜)
  have htR : 0 < (t : ℝ) := ht
  have hC : 0 ≤ 1 + (t : ℝ)⁻¹ := by positivity
  have hw : ∀ j, ‖w j‖ ≤ 1 + (t : ℝ)⁻¹ := by
    intro j
    have hr : 0 ≤ r j := energyEigenrate_nonneg i D h hd j
    rw [show ‖w j‖ = |(r j + 1) * Real.exp (-r j * t)| from RCLike.norm_ofReal _]
    rw [abs_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
    exact Smoothability.HeatCompactness.heatResolventWeight_bound hr htR
  refine ⟨b.boundedDiagonal w hC hw, ?_⟩
  apply b.continuousLinearMap_ext
  intro j
  have hne : ((r j + 1 : ℝ) : 𝕜) ≠ 0 :=
    RCLike.ofReal_ne_zero.mpr (ne_of_gt
      (add_pos_of_nonneg_of_pos (energyEigenrate_nonneg i D h hd j) zero_lt_one))
  have hcancel : w j * (j.1 : 𝕜) = (Real.exp (-r j * t) : 𝕜) := by
    rw [show w j = ((r j + 1 : ℝ) : 𝕜) * (Real.exp (-r j * t) : 𝕜) from
      RCLike.ofReal_mul _ _]
    rw [← energyEigenrate_inv_add_one i D h j]
    change (((r j + 1 : ℝ) : 𝕜) * (Real.exp (-r j * t) : 𝕜)) *
      ((r j + 1 : ℝ) : 𝕜)⁻¹ = _
    rw [mul_right_comm, mul_inv_cancel₀ hne, one_mul]
  change b.spectralHeat r (energyEigenrate_nonneg i D h hd) t (b j) =
    (energyResolvent i D h).comp (b.boundedDiagonal w hC hw) (b j)
  rw [HilbertBasis.spectralHeat_apply_basis, comp_apply,
    HilbertBasis.boundedDiagonal_apply_basis, map_smul,
    energyEigenbasis_apply, smul_smul, hcancel]

/-- Compactness of the actual energy heat operator for strictly positive time. -/
theorem energyHeat_isCompactOperator (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i) (t : ℝ≥0) (ht : 0 < t) :
    IsCompactOperator (energyHeat i D h hc hd t) := by
  obtain ⟨B,hB⟩ := energyHeat_factor_resolvent i D h hc hd t ht
  rw [hB]
  exact (energyResolvent_isCompactOperator i D h hc).comp_clm B

end ContinuousLinearMap
