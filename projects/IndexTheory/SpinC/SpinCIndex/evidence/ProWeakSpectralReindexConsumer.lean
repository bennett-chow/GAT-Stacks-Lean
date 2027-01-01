import IndexTheory.SpinCIndex.SpectralReindex

/-! Reindex the ORIGINAL energy-resolvent modes directly by weak energy rates.
No smooth representative is needed for this spectral multiplicity comparison. -/

noncomputable section
open ContinuousLinearMap Module.End RCLike
namespace IndexTheory.SpinCIndex.ProWeakSpectralReindexConsumer

variable {𝕜 V H F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  (i : V →L[𝕜] H) (D : V →L[𝕜] F)

omit [CompleteSpace V] [CompleteSpace H] [CompleteSpace F] in
/-- Every nontrivial original weak energy rate is nonnegative. -/
theorem weakRate_nonneg
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    {r : ℝ} (hr : weakEnergyEigenspace i D r ≠ ⊥) : 0 ≤ r := by
  by_contra hn
  exact hr (weakEnergyEigenspace_eq_bot_of_neg i D h (lt_of_not_ge hn))

/-- Nontrivial weak energy eigenspaces are exactly the corresponding original
resolvent eigenspaces under the unchanged inclusion. -/
theorem weakRate_iff_resolvent
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (r : ℝ) (hr : r + 1 ≠ 0) :
    weakEnergyEigenspace i D r ≠ ⊥ ↔
      HasEigenvalue (energyResolvent i D h).toLinearMap (((r + 1 : ℝ) : 𝕜)⁻¹) := by
  rw [hasEigenvalue_iff, ← Submodule.nontrivial_iff_ne_bot,
    ← Submodule.nontrivial_iff_ne_bot]
  exact (weakEnergyEigenspaceEquiv i D h r hr).toEquiv.nontrivial_congr

/-- Actual resolvent eigenvalues biject with the original weak real squared
rates. The map is `μ ↦ μ⁻¹-1`, retaining all multiplicities separately. -/
def eigenvalueEquiv
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hd : DenseRange i) :
    Eigenvalues (energyResolvent i D h).toLinearMap ≃
      {r : ℝ // weakEnergyEigenspace i D r ≠ ⊥} where
  toFun μ := ⟨energyEigenvalueRate i D h μ, by
    have hn := energyEigenvalueRate_nonneg i D h hd μ
    apply (weakRate_iff_resolvent i D h _
      (ne_of_gt (add_pos_of_nonneg_of_pos hn zero_lt_one))).mpr
    rw [energyEigenvalueRate_inv_add_one]
    exact μ.property⟩
  invFun r := ⟨(((r.1 + 1 : ℝ) : 𝕜)⁻¹), by
    have hn := weakRate_nonneg i D h r.property
    exact (weakRate_iff_resolvent i D h r.1
      (ne_of_gt (add_pos_of_nonneg_of_pos hn zero_lt_one))).mp r.property⟩
  left_inv μ := by
    apply Subtype.ext
    exact energyEigenvalueRate_inv_add_one i D h μ
  right_inv r := by
    apply Subtype.ext
    change (re (((r.1 + 1 : ℝ) : 𝕜)⁻¹))⁻¹ - 1 = r.1
    simp only [← ofReal_inv, ofReal_re, inv_inv, add_sub_cancel_right]

/-- Reindexing preserves the actual dimension of the corresponding eigenspace. -/
theorem eigenvalueEquiv_finrank
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hd : DenseRange i)
    (μ : Eigenvalues (energyResolvent i D h).toLinearMap) :
    Module.finrank 𝕜 (weakEnergyEigenspace i D (eigenvalueEquiv i D h hd μ).1) =
      Module.finrank 𝕜 (eigenspace (energyResolvent i D h).toLinearMap (μ : 𝕜)) := by
  have hn := energyEigenvalueRate_nonneg i D h hd μ
  have he := (weakEnergyEigenspaceEquiv i D h _
    (ne_of_gt (add_pos_of_nonneg_of_pos hn zero_lt_one))).finrank_eq
  rw [energyEigenvalueRate_inv_add_one] at he
  exact he

/-- Regroup the original resolvent modes, retaining their multiplicities, into
the original weak energy eigenspaces. Convergence is preserved. -/
theorem hasSum_weighted_weak_multiplicities
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hd : DenseRange i) (w : ℝ → ℝ)
    (hs : Summable (fun j : EnergyEigenmode i D h => w (energyEigenrate i D h j))) :
    HasSum (fun r : ℝ => w r * (Module.finrank 𝕜 (weakEnergyEigenspace i D r) : ℝ))
      (∑' j : EnergyEigenmode i D h, w (energyEigenrate i D h j)) := by
  have hσ : HasSum
      (fun μ : Eigenvalues (energyResolvent i D h).toLinearMap =>
        w (energyEigenvalueRate i D h μ) *
          (Module.finrank 𝕜 (eigenspace (energyResolvent i D h).toLinearMap (μ : 𝕜)) : ℝ))
      (∑' j : EnergyEigenmode i D h, w (energyEigenrate i D h j)) := by
    apply hs.hasSum.sigma
    intro μ
    simpa only [energyEigenrate, energyEigenvalueRate, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using
      (hasSum_fintype (fun _ : Fin (Module.finrank 𝕜
        (eigenspace (energyResolvent i D h).toLinearMap (μ : 𝕜))) =>
          w (energyEigenvalueRate i D h μ)))
  have hsupport : Function.support (fun r : ℝ => w r *
      (Module.finrank 𝕜 (weakEnergyEigenspace i D r) : ℝ)) ⊆
      {r : ℝ | weakEnergyEigenspace i D r ≠ ⊥} := by
    intro r hr
    change w r * (Module.finrank 𝕜 (weakEnergyEigenspace i D r) : ℝ) ≠ 0 at hr
    by_contra hn
    have hz : weakEnergyEigenspace i D r = ⊥ := not_not.mp hn
    have hzdim : Module.finrank 𝕜 (weakEnergyEigenspace i D r) = 0 :=
      (congrArg (fun S : Submodule 𝕜 V => Module.finrank 𝕜 S) hz).trans (by simp)
    exact hr (by rw [hzdim, Nat.cast_zero, mul_zero])
  apply (hasSum_subtype_iff_of_support_subset hsupport).mp
  apply (eigenvalueEquiv i D h hd).hasSum_iff.mp
  apply hσ.congr_fun
  intro μ
  simp only [Function.comp_apply]
  rw [eigenvalueEquiv_finrank i D h hd μ]
  rfl

/-- For nonnegative weights the regrouping preserves summability in both
directions. Thus convergence of one chirality can be transported to the other. -/
theorem summable_weighted_modes_iff
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hd : DenseRange i) (w : ℝ → ℝ) (hw : ∀ r, 0 ≤ w r) :
    Summable (fun j : EnergyEigenmode i D h => w (energyEigenrate i D h j)) ↔
      Summable (fun r : ℝ => w r * (Module.finrank 𝕜 (weakEnergyEigenspace i D r) : ℝ)) := by
  constructor
  · intro hs
    exact (hasSum_weighted_weak_multiplicities i D h hd w hs).summable
  · intro hs
    have hsub := hs.subtype (fun r => weakEnergyEigenspace i D r ≠ ⊥)
    have he := (eigenvalueEquiv i D h hd).summable_iff.mpr hsub
    have hμ : Summable (fun μ : Eigenvalues (energyResolvent i D h).toLinearMap =>
        w (energyEigenvalueRate i D h μ) *
          (Module.finrank 𝕜 (eigenspace (energyResolvent i D h).toLinearMap (μ : 𝕜)) : ℝ)) := by
      apply he.congr
      intro μ
      simp only [Function.comp_apply]
      rw [eigenvalueEquiv_finrank i D h hd μ]
      rfl
    apply (summable_sigma_of_nonneg (fun j => hw (energyEigenrate i D h j))).mpr
    constructor
    · intro μ
      exact (hasSum_fintype _).summable
    · simpa only [energyEigenrate, energyEigenvalueRate, tsum_fintype, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using hμ


#check @weakRate_nonneg
#print axioms weakRate_nonneg
#check @weakRate_iff_resolvent
#print axioms weakRate_iff_resolvent
#check @eigenvalueEquiv
#print axioms eigenvalueEquiv
#check @eigenvalueEquiv_finrank
#print axioms eigenvalueEquiv_finrank
#check @hasSum_weighted_weak_multiplicities
#print axioms hasSum_weighted_weak_multiplicities
#check @summable_weighted_modes_iff
#print axioms summable_weighted_modes_iff
#print eigenvalueEquiv
end IndexTheory.SpinCIndex.ProWeakSpectralReindexConsumer
