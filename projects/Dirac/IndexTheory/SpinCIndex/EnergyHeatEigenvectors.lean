import IndexTheory.SpinCIndex.EnergyHeat
import IndexTheory.SpinCIndex.SpectralMultiplier
import IndexTheory.SpinCIndex.SmoothEnergyCore

/-!
# Heat evolution of original weak and smooth eigenvectors

The actual energy heat operator acts on every weak eigenvector by its real
heat rate. Via the faithful smooth core this proves the same identity for the
original smooth composite Dirac operator. Weak-to-smooth surjectivity is not
needed for this direction of comparison.
-/

noncomputable section

open RCLike Module.End
open scoped NNReal

namespace ContinuousLinearMap

variable {𝕜 V H F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Every eigenvector of the original resolvent evolves by the corresponding
unshifted heat rate, independently of the eigenbasis used in the construction. -/
theorem energyHeat_apply_of_resolvent_eigenvector
    (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i) (t : ℝ≥0)
    {r : ℝ} {x : H}
    (hx : energyResolvent i D h x = (((r + 1 : ℝ) : 𝕜)⁻¹) • x) :
    energyHeat i D h hc hd t x = (Real.exp (-r * t) : 𝕜) • x := by
  let b := energyEigenbasis i D h hc hd
  let w : 𝕜 → 𝕜 := fun μ => (Real.exp (-((re μ)⁻¹ - 1) * t) : 𝕜)
  have hw (j : EnergyEigenmode i D h) : ‖w (j.1 : 𝕜)‖ ≤ 1 := by
    dsimp [w]
    rw [norm_ofReal, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (energyEigenrate_nonneg i D h hd j)) t.2
  have he := b.boundedDiagonal_apply_of_eigenvector (energyResolvent i D h)
    (energyResolvent_isSymmetric i D h) (fun j => (j.1 : 𝕜))
    (energyEigenbasis_apply i D h hc hd) w zero_le_one hw hx
  have hwν : w (((r + 1 : ℝ) : 𝕜)⁻¹) = (Real.exp (-r * t) : 𝕜) := by
    simp only [w, ← ofReal_inv, ofReal_re, inv_inv, add_sub_cancel_right]
  rw [hwν] at he
  exact he

/-- The same heat family acts exponentially on original weak energy eigenvectors. -/
theorem energyHeat_apply_weak_eigenvector
    (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i) (t : ℝ≥0)
    {r : ℝ} (hr : 0 ≤ r) {u : V} (hu : u ∈ weakEnergyEigenspace i D r) :
    energyHeat i D h hc hd t (i u) = (Real.exp (-r * t) : 𝕜) • i u := by
  have hm := (weakEnergyEigenspaceEquiv i D h r
    (ne_of_gt (add_pos_of_nonneg_of_pos hr zero_lt_one)) ⟨u, hu⟩).property
  exact energyHeat_apply_of_resolvent_eigenvector i D h hc hd t (mem_eigenspace_iff.mp hm)

end ContinuousLinearMap

namespace IndexTheory.SpinCIndex.SmoothEnergyCore

variable {𝕜 E E' V H F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E']
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {i : V →L[𝕜] H} {D : V →L[𝕜] F} {f : E →ₗ[𝕜] E'} {g : E' →ₗ[𝕜] E}

omit [CompleteSpace V] [CompleteSpace H] [CompleteSpace F] in
/-- If the original smooth embedding is dense, the agreed form-domain
inclusion is dense as well; no extra density producer is necessary. -/
theorem denseRange_inclusion (C : SmoothEnergyCore i D f g)
    (hd : DenseRange C.sourceEmbedding) : DenseRange i := by
  apply hd.mono
  rintro y ⟨x, rfl⟩
  exact ⟨C.lift x, C.inclusion_eq x⟩

/-- Heat evolution of an original smooth composite eigenvector, through the
same faithful L² embedding. This needs no weak-to-smooth regularity input. -/
theorem energyHeat_apply_eigenvector (C : SmoothEnergyCore i D f g)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i) (t : ℝ≥0)
    {r : ℝ} (hr : 0 ≤ r) {x : E} (hx : x ∈ eigenspace (g.comp f) (r : 𝕜)) :
    ContinuousLinearMap.energyHeat i D h hc hd t (C.sourceEmbedding x) =
      (Real.exp (-r * t) : 𝕜) • C.sourceEmbedding x := by
  have hu := (C.lift_mem_weakEnergyEigenspace_iff r x).mpr hx
  simpa only [C.inclusion_eq] using
    ContinuousLinearMap.energyHeat_apply_weak_eigenvector i D h hc hd t hr hu

end IndexTheory.SpinCIndex.SmoothEnergyCore
