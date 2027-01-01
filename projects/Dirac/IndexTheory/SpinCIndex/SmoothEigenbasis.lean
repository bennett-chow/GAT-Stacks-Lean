import IndexTheory.SpinCIndex.EnergyEigenbasis
import IndexTheory.SpinCIndex.SmoothEnergyCore

/-!
# Original smooth representatives of the constructed energy eigenbasis

Weak smooth representability is the explicit external regularity input. The
resulting smooth eigenvectors map to the same original Hilbert basis, so their
normalization, completeness and use in section kernels cannot drift to an
unrelated chosen spectrum.
-/

noncomputable section

open ContinuousLinearMap Module.End

namespace IndexTheory.SpinCIndex.SmoothEnergyCore

variable {𝕜 E E' V H F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E']
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {i : V →L[𝕜] H} {D : V →L[𝕜] F} {f : E →ₗ[𝕜] E'} {g : E' →ₗ[𝕜] E}

/-- The original smooth representative of the actual resolvent basis vector.
Only weak smooth representability is assumed; the smooth eigen-equation is
proved by the existing smooth-core equivalence. -/
def smoothEigenvector (C : SmoothEnergyCore i D f g)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i)
    (hreg : ∀ r : ℝ, 0 ≤ r → ∀ u : weakEnergyEigenspace i D r,
      ∃ x, C.lift x = (u : V)) (j : EnergyEigenmode i D h) :
    eigenspace (g.comp f) (energyEigenrate i D h j : 𝕜) :=
  (C.eigenspaceEquiv (energyEigenrate i D h j)
    (hreg _ (energyEigenrate_nonneg i D h hd j))).symm
      (energyEigenvectorLift i D h hc hd j)

/-- Its original form-domain lift is exactly the previously constructed weak
eigenvector, not just a vector with the same eigenvalue. -/
theorem smoothEigenvector_lift (C : SmoothEnergyCore i D f g)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i)
    (hreg : ∀ r : ℝ, 0 ≤ r → ∀ u : weakEnergyEigenspace i D r,
      ∃ x, C.lift x = (u : V)) (j : EnergyEigenmode i D h) :
    C.lift (C.smoothEigenvector h hc hd hreg j) = energyEigenvectorLift i D h hc hd j := by
  exact congrArg Subtype.val ((C.eigenspaceEquiv (energyEigenrate i D h j)
    (hreg _ (energyEigenrate_nonneg i D h hd j))).apply_symm_apply _)

/-- The original faithful L² embedding is exactly the original Hilbert basis. -/
theorem smoothEigenvector_embedding (C : SmoothEnergyCore i D f g)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i)
    (hreg : ∀ r : ℝ, 0 ≤ r → ∀ u : weakEnergyEigenspace i D r,
      ∃ x, C.lift x = (u : V)) (j : EnergyEigenmode i D h) :
    C.sourceEmbedding (C.smoothEigenvector h hc hd hreg j) = energyEigenbasis i D h hc hd j := by
  rw [← C.inclusion_eq, C.smoothEigenvector_lift, energyEigenvectorLift_inclusion]

/-- These original smooth eigenvectors have unit norm in their original L²
inner product, as required by the same-measure trace integration theorem. -/
theorem smoothEigenvector_norm (C : SmoothEnergyCore i D f g)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i)
    (hreg : ∀ r : ℝ, 0 ≤ r → ∀ u : weakEnergyEigenspace i D r,
      ∃ x, C.lift x = (u : V)) (j : EnergyEigenmode i D h) :
    ‖(C.smoothEigenvector h hc hd hreg j : E)‖ = 1 := by
  rw [← C.sourceEmbedding.norm_map, C.smoothEigenvector_embedding]
  exact (energyEigenbasis i D h hc hd).orthonormal.norm_eq_one j

/-- The original smooth composite, rather than an unrelated diagonal map,
has these actual rates and eigenvectors. -/
theorem smoothEigenvector_equation (C : SmoothEnergyCore i D f g)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i)
    (hreg : ∀ r : ℝ, 0 ≤ r → ∀ u : weakEnergyEigenspace i D r,
      ∃ x, C.lift x = (u : V)) (j : EnergyEigenmode i D h) :
    g (f (C.smoothEigenvector h hc hd hreg j)) =
      (energyEigenrate i D h j : 𝕜) • (C.smoothEigenvector h hc hd hreg j : E) :=
  mem_eigenspace_iff.mp (C.smoothEigenvector h hc hd hreg j).property

end IndexTheory.SpinCIndex.SmoothEnergyCore
