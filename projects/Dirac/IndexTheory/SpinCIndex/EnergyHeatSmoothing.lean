import IndexTheory.SpinCIndex.EnergyGenerator
import IndexTheory.SpinCIndex.SpectralHeatSmoothing

/-!
# The original Dirac square of a positive-time heat representative

Once an actual original smooth representative is constructed, its original
smooth square equals the constructed heat graph vector. Strong heat evolution
then has derivative minus that same original square. Neither conclusion assumes
the geometric heat equation or a heat-trace summability hypothesis.
-/

noncomputable section

open ContinuousLinearMap

namespace IndexTheory.SpinCIndex.SmoothEnergyCore

variable {E E' V H F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {i : V →L[ℂ] H} {D : V →L[ℂ] F} {f : E →ₗ[ℂ] E'} {g : E' →ₗ[ℂ] E}

/-- The square of an actual smooth heat output is the SAME original graph
vector; no independently postulated PDE is required. -/
theorem smooth_square_eq_heatGraph (C : SmoothEnergyCore i D f g)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i) (u : H) (s : E)
    {t : ℝ} (ht : 0 < t)
    (hs : C.sourceEmbedding s = energyHeat i D h hc hd t.toNNReal u) :
    C.sourceEmbedding (g (f s)) =
      (energyEigenbasis i D h hc hd).heatGraph (energyEigenrate i D h)
        (energyEigenrate_nonneg i D h hd) t ht u := by
  apply (energyEigenbasis i D h hc hd).repr.injective
  ext j
  rw [C.smooth_square_repr h hc hd s j,
    (energyEigenbasis i D h hc hd).heatGraph_repr, hs]
  rfl

/-- Positive-time heat from ANY Hilbert input differentiates to the original
Dirac square of its actual smooth representative. -/
theorem hasDerivAt_energyHeat_of_smooth_representative (C : SmoothEnergyCore i D f g)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i) (u : H) (s : E)
    {t : ℝ} (ht : 0 < t)
    (hs : C.sourceEmbedding s = energyHeat i D h hc hd t.toNNReal u) :
    HasDerivAt (fun τ : ℝ => energyHeat i D h hc hd τ.toNNReal u)
      (-C.sourceEmbedding (g (f s))) t := by
  rw [C.smooth_square_eq_heatGraph h hc hd u s ht hs]
  exact (energyEigenbasis i D h hc hd).hasDerivAt_spectralHeat_without_trace
    (energyEigenrate i D h) (energyEigenrate_nonneg i D h hd) u ht

end IndexTheory.SpinCIndex.SmoothEnergyCore
