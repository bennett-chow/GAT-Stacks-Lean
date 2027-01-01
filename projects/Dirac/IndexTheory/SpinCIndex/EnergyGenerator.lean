import IndexTheory.SpinCIndex.SmoothResolvent
import IndexTheory.SpinCIndex.SpectralHeatGenerator
import IndexTheory.SpinCIndex.EnergyHeat

/-!
# Heat differentiation for the original smooth Dirac square

The original variational inverse and formal Green pairing determine Fourier
coefficients of the original smooth composite. The strong heat equation on
that core then follows without weak eigenvector regularity or trace summability.
-/

noncomputable section

open ContinuousLinearMap

namespace ContinuousLinearMap

variable {V H F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Fourier coefficients of the SAME energy resolvent in its original basis. -/
theorem energyResolvent_repr (i : V →L[ℂ] H) (D : V →L[ℂ] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i) (u : H) (j : EnergyEigenmode i D h) :
    (energyEigenbasis i D h hc hd).repr (energyResolvent i D h u) j =
      (j.1 : ℂ) * (energyEigenbasis i D h hc hd).repr u j := by
  simp only [(energyEigenbasis i D h hc hd).repr_apply_apply]
  calc
    _ = inner ℂ (energyResolvent i D h (energyEigenbasis i D h hc hd j)) u :=
      ((energyResolvent_isSymmetric i D h) (energyEigenbasis i D h hc hd j) u).symm
    _ = _ := by
      rw [energyEigenbasis_apply, inner_smul_left]
      exact congrArg (fun z : ℂ => z * inner ℂ (energyEigenbasis i D h hc hd j) u)
        ((energyResolvent_isSymmetric i D h).conj_eigenvalue_eq_self j.1.property)

end ContinuousLinearMap

namespace IndexTheory.SpinCIndex.SmoothEnergyCore

variable {E E' V H F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {i : V →L[ℂ] H} {D : V →L[ℂ] F} {f : E →ₗ[ℂ] E'} {g : E' →ₗ[ℂ] E}

/-- The original smooth composite has the original spectral graph coefficients.
This uses the variational inverse, not a replacement diagonal differential. -/
theorem smooth_square_repr (C : SmoothEnergyCore i D f g)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i) (s : E) (j : EnergyEigenmode i D h) :
    (energyEigenbasis i D h hc hd).repr (C.sourceEmbedding (g (f s))) j =
      (energyEigenrate i D h j : ℂ) *
        (energyEigenbasis i D h hc hd).repr (C.sourceEmbedding s) j := by
  have he := congrArg (fun u => (energyEigenbasis i D h hc hd).repr u j)
    (C.energyResolvent_shifted_smooth h s)
  rw [energyResolvent_repr, ← energyEigenrate_inv_add_one i D h j] at he
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
    C.sourceEmbedding.map_add, (energyEigenbasis i D h hc hd).repr.map_add] at he
  have hn : ((energyEigenrate i D h j + 1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith [energyEigenrate_nonneg i D h hd j]))
  change ((energyEigenrate i D h j + 1 : ℝ) : ℂ)⁻¹ *
    ((energyEigenbasis i D h hc hd).repr (C.sourceEmbedding (g (f s))) j +
      (energyEigenbasis i D h hc hd).repr (C.sourceEmbedding s) j) =
    (energyEigenbasis i D h hc hd).repr (C.sourceEmbedding s) j at he
  have he' := (inv_mul_eq_iff_eq_mul₀ hn).mp he
  calc
    _ = ((energyEigenbasis i D h hc hd).repr (C.sourceEmbedding (g (f s))) j +
        (energyEigenbasis i D h hc hd).repr (C.sourceEmbedding s) j) -
        (energyEigenbasis i D h hc hd).repr (C.sourceEmbedding s) j := by ring
    _ = ((energyEigenrate i D h j + 1 : ℝ) : ℂ) *
        (energyEigenbasis i D h hc hd).repr (C.sourceEmbedding s) j -
        (energyEigenbasis i D h hc hd).repr (C.sourceEmbedding s) j := by rw [he']
    _ = _ := by push_cast; ring

/-- Integral evolution for the original smooth square, including time zero. -/
theorem integral_energyHeat_smooth_square (C : SmoothEnergyCore i D f g)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i) (s : E) {t : ℝ} (ht : 0 ≤ t) :
    (∫ τ in (0 : ℝ)..t, energyHeat i D h hc hd τ.toNNReal (C.sourceEmbedding (g (f s)))) =
      C.sourceEmbedding s - energyHeat i D h hc hd t.toNNReal (C.sourceEmbedding s) :=
  HilbertBasis.integral_spectralHeat_graph _ _ _ _ _ (C.smooth_square_repr h hc hd s) ht

/-- The strong positive-time heat derivative uses the ORIGINAL smooth Dirac
square. It does not require heat-trace summability or smooth eigenspinors. -/
theorem hasDerivAt_energyHeat_smooth_square (C : SmoothEnergyCore i D f g)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i) (s : E) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ : ℝ => energyHeat i D h hc hd τ.toNNReal (C.sourceEmbedding s))
      (-energyHeat i D h hc hd t.toNNReal (C.sourceEmbedding (g (f s)))) t :=
  HilbertBasis.hasDerivAt_spectralHeat_of_graph _ _ _ _ _ (C.smooth_square_repr h hc hd s) ht

end IndexTheory.SpinCIndex.SmoothEnergyCore
