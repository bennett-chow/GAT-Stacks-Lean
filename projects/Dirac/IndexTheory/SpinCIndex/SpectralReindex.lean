import IndexTheory.SpinCIndex.SmoothEigenbasis
import IndexTheory.SpinCIndex.SpectralCancellation
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Reindexing the actual resolvent spectrum by original smooth squared rates

The bijection below is between genuine eigenspaces of the original operators.
Weak smooth representability is explicit. No characteristic number or desired
trace/index equality is used in this comparison.
-/

noncomputable section

open ContinuousLinearMap Module.End RCLike

namespace ContinuousLinearMap

variable {𝕜 V H F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The original squared rate attached to an actual resolvent eigenvalue,
before choosing any multiplicity index. -/
def energyEigenvalueRate (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (μ : Eigenvalues (energyResolvent i D h).toLinearMap) : ℝ :=
  (re (μ : 𝕜))⁻¹ - 1

/-- The label is nonnegative by positivity of the same energy resolvent. -/
theorem energyEigenvalueRate_nonneg (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hd : DenseRange i) (μ : Eigenvalues (energyResolvent i D h).toLinearMap) :
    0 ≤ energyEigenvalueRate i D h μ := by
  have he := energyResolvent_eigenvalue_eq_ofReal_re i D h μ.property
  have hμ : HasEigenvalue (energyResolvent i D h).toLinearMap (re (μ : 𝕜) : 𝕜) :=
    he.symm ▸ μ.property
  exact energyResolvent_inv_eigenvalue_sub_one_nonneg i D h hd hμ

/-- Restoring the unit resolvent shift gives the same original eigenvalue. -/
theorem energyEigenvalueRate_inv_add_one (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (μ : Eigenvalues (energyResolvent i D h).toLinearMap) :
    ((energyEigenvalueRate i D h μ + 1 : ℝ) : 𝕜)⁻¹ = (μ : 𝕜) := by
  simp only [energyEigenvalueRate, sub_add_cancel, ofReal_inv, inv_inv]
  exact energyResolvent_eigenvalue_eq_ofReal_re i D h μ.property

end ContinuousLinearMap

namespace IndexTheory.SpinCIndex.SmoothEnergyCore

variable {𝕜 E E' V H F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E']
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {i : V →L[𝕜] H} {D : V →L[𝕜] F} {f : E →ₗ[𝕜] E'} {g : E' →ₗ[𝕜] E}

/-- The original smooth square has no negative real spectral rates. -/
theorem eigenspace_eq_bot_of_neg (C : SmoothEnergyCore i D f g)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    {r : ℝ} (hr : r < 0) : eigenspace (g.comp f) (r : 𝕜) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  apply C.lift_injective
  rw [map_zero]
  have hw := (C.lift_mem_weakEnergyEigenspace_iff r x).mpr hx
  rw [weakEnergyEigenspace_eq_bot_of_neg i D h hr] at hw
  exact hw

/-- Every original smooth real eigenvalue is nonnegative. -/
theorem eigenvalue_nonneg (C : SmoothEnergyCore i D f g)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    {r : ℝ} (hr : HasEigenvalue (g.comp f) (r : 𝕜)) : 0 ≤ r := by
  by_contra hn
  exact hr (C.eigenspace_eq_bot_of_neg h (lt_of_not_ge hn))

/-- Smooth and weak zero modes are the actual kernels of the original first
order maps. Only smooth representability at rate zero is needed. -/
def kernelEquiv (C : SmoothEnergyCore i D f g)
    (hreg : ∀ u : weakEnergyEigenspace i D 0, ∃ x, C.lift x = (u : V)) :
    f.ker ≃ₗ[𝕜] D.ker := by
  have he := C.eigenspaceEquiv 0 hreg
  rw [show ((0 : ℝ) : 𝕜) = 0 from ofReal_zero] at he
  change eigenspace (g.comp f) (0 : 𝕜) ≃ₗ[𝕜] weakEnergyEigenspace i D 0 at he
  rw [eigenspace_zero, LinearMap.ker_comp_eq_of_formal_pairing f g C.formal_pairing,
    weakEnergyEigenspace_zero] at he
  exact he

variable [CompleteSpace V] [CompleteSpace H] [CompleteSpace F]

/-- The nontrivial eigenspaces correspond under the proved original-embedding
linear equivalence. This is an eigenvalue statement, not assumed spectral data. -/
theorem hasEigenvalue_iff_resolvent (C : SmoothEnergyCore i D f g)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (r : ℝ) (hr : r + 1 ≠ 0)
    (hreg : ∀ u : weakEnergyEigenspace i D r, ∃ x, C.lift x = (u : V)) :
    HasEigenvalue (g.comp f) (r : 𝕜) ↔
      HasEigenvalue (energyResolvent i D h).toLinearMap (((r + 1 : ℝ) : 𝕜)⁻¹) := by
  rw [hasEigenvalue_iff, hasEigenvalue_iff, ← Submodule.nontrivial_iff_ne_bot,
    ← Submodule.nontrivial_iff_ne_bot]
  exact (C.resolventEigenspaceEquiv h r hr hreg).toEquiv.nontrivial_congr

/-- Actual resolvent eigenvalues biject with the original smooth real squared
rates. The map is `μ ↦ μ⁻¹-1`, retaining all multiplicities separately. -/
def eigenvalueEquiv (C : SmoothEnergyCore i D f g)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hd : DenseRange i)
    (hreg : ∀ r : ℝ, 0 ≤ r → ∀ u : weakEnergyEigenspace i D r,
      ∃ x, C.lift x = (u : V)) :
    Eigenvalues (energyResolvent i D h).toLinearMap ≃
      {r : ℝ // HasEigenvalue (g.comp f) (r : 𝕜)} where
  toFun μ := ⟨energyEigenvalueRate i D h μ, by
    have hn := energyEigenvalueRate_nonneg i D h hd μ
    apply (C.hasEigenvalue_iff_resolvent h _
      (ne_of_gt (add_pos_of_nonneg_of_pos hn zero_lt_one)) (hreg _ hn)).mpr
    rw [energyEigenvalueRate_inv_add_one]
    exact μ.property⟩
  invFun r := ⟨(((r.1 + 1 : ℝ) : 𝕜)⁻¹), by
    have hn := C.eigenvalue_nonneg h r.property
    exact (C.hasEigenvalue_iff_resolvent h r.1
      (ne_of_gt (add_pos_of_nonneg_of_pos hn zero_lt_one)) (hreg _ hn)).mp r.property⟩
  left_inv μ := by
    apply Subtype.ext
    exact energyEigenvalueRate_inv_add_one i D h μ
  right_inv r := by
    apply Subtype.ext
    change (re (((r.1 + 1 : ℝ) : 𝕜)⁻¹))⁻¹ - 1 = r.1
    simp only [← ofReal_inv, ofReal_re, inv_inv, add_sub_cancel_right]

/-- Reindexing preserves the actual dimension of the corresponding eigenspace. -/
theorem eigenvalueEquiv_finrank (C : SmoothEnergyCore i D f g)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hd : DenseRange i)
    (hreg : ∀ r : ℝ, 0 ≤ r → ∀ u : weakEnergyEigenspace i D r,
      ∃ x, C.lift x = (u : V))
    (μ : Eigenvalues (energyResolvent i D h).toLinearMap) :
    Module.finrank 𝕜 (eigenspace (g.comp f) ((C.eigenvalueEquiv h hd hreg μ).1 : 𝕜)) =
      Module.finrank 𝕜 (eigenspace (energyResolvent i D h).toLinearMap (μ : 𝕜)) := by
  have hn := energyEigenvalueRate_nonneg i D h hd μ
  have he := (C.resolventEigenspaceEquiv h _
    (ne_of_gt (add_pos_of_nonneg_of_pos hn zero_lt_one)) (hreg _ hn)).finrank_eq
  rw [energyEigenvalueRate_inv_add_one] at he
  exact he

/-- Regroup the original resolvent modes, retaining their multiplicities, into
the eigenspaces of the original smooth composite. Convergence is preserved. -/
theorem hasSum_weighted_smooth_multiplicities (C : SmoothEnergyCore i D f g)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hd : DenseRange i)
    (hreg : ∀ r : ℝ, 0 ≤ r → ∀ u : weakEnergyEigenspace i D r,
      ∃ x, C.lift x = (u : V)) (w : ℝ → ℝ)
    (hs : Summable (fun j : EnergyEigenmode i D h => w (energyEigenrate i D h j))) :
    HasSum (fun r : ℝ => w r * (Module.finrank 𝕜 (eigenspace (g.comp f) (r : 𝕜)) : ℝ))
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
      (Module.finrank 𝕜 (eigenspace (g.comp f) (r : 𝕜)) : ℝ)) ⊆
      {r : ℝ | HasEigenvalue (g.comp f) (r : 𝕜)} := by
    intro r hr
    change w r * (Module.finrank 𝕜 (eigenspace (g.comp f) (r : 𝕜)) : ℝ) ≠ 0 at hr
    by_contra hn
    have hz : eigenspace (g.comp f) (r : 𝕜) = ⊥ := not_not.mp hn
    have hzdim : Module.finrank 𝕜 (eigenspace (g.comp f) (r : 𝕜)) = 0 :=
      (congrArg (fun S : Submodule 𝕜 E => Module.finrank 𝕜 S) hz).trans (by simp)
    exact hr (by rw [hzdim, Nat.cast_zero, mul_zero])
  apply (hasSum_subtype_iff_of_support_subset hsupport).mp
  apply (C.eigenvalueEquiv h hd hreg).hasSum_iff.mp
  apply hσ.congr_fun
  intro μ
  simp only [Function.comp_apply]
  rw [C.eigenvalueEquiv_finrank h hd hreg μ]
  rfl

/-- For nonnegative weights the regrouping preserves summability in both
directions. Thus convergence of one chirality can be transported to the other. -/
theorem summable_weighted_modes_iff (C : SmoothEnergyCore i D f g)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hd : DenseRange i)
    (hreg : ∀ r : ℝ, 0 ≤ r → ∀ u : weakEnergyEigenspace i D r,
      ∃ x, C.lift x = (u : V)) (w : ℝ → ℝ) (hw : ∀ r, 0 ≤ w r) :
    Summable (fun j : EnergyEigenmode i D h => w (energyEigenrate i D h j)) ↔
      Summable (fun r : ℝ => w r * (Module.finrank 𝕜 (eigenspace (g.comp f) (r : 𝕜)) : ℝ)) := by
  constructor
  · intro hs
    exact (C.hasSum_weighted_smooth_multiplicities h hd hreg w hs).summable
  · intro hs
    have hsub := hs.subtype (fun r => HasEigenvalue (g.comp f) (r : 𝕜))
    have he := (C.eigenvalueEquiv h hd hreg).summable_iff.mpr hsub
    have hμ : Summable (fun μ : Eigenvalues (energyResolvent i D h).toLinearMap =>
        w (energyEigenvalueRate i D h μ) *
          (Module.finrank 𝕜 (eigenspace (energyResolvent i D h).toLinearMap (μ : 𝕜)) : ℝ)) := by
      apply he.congr
      intro μ
      simp only [Function.comp_apply]
      rw [C.eigenvalueEquiv_finrank h hd hreg μ]
      rfl
    apply (summable_sigma_of_nonneg (fun j => hw (energyEigenrate i D h j))).mpr
    constructor
    · intro μ
      exact (hasSum_fintype _).summable
    · simpa only [energyEigenrate, energyEigenvalueRate, tsum_fintype, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using hμ

end IndexTheory.SpinCIndex.SmoothEnergyCore
