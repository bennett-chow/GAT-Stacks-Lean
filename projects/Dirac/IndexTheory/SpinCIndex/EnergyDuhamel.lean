import IndexTheory.SpinCIndex.EnergyGenerator
import IndexTheory.SpinCIndex.HeatDuhamelDerivative

/-!
# Duhamel differentiation for the original smooth differential

Only the L² derivative of the original smooth curve is supplied. The backwards
heat derivative uses the original opposite-chirality composite, proved from
the original energy realization. No heat equation is taken as a premise.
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

/-- The derivative of actual backwards heat applied to an original smooth
curve is the heat evolution of its ORIGINAL heat-equation residual. -/
theorem hasDerivAt_energyHeat_backward_smooth (C : SmoothEnergyCore i D f g)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i)
    (u : ℝ → E) (u' : E) {s T : ℝ} (hsT : s < T)
    (hu : HasDerivAt (fun a => C.sourceEmbedding (u a)) (C.sourceEmbedding u') s) :
    HasDerivAt (fun a => energyHeat i D h hc hd (T - a).toNNReal (C.sourceEmbedding (u a)))
      (energyHeat i D h hc hd (T - s).toNNReal (C.sourceEmbedding (u' + g (f (u s))))) s := by
  simpa only [energyHeat, C.sourceEmbedding.map_add] using
    (energyEigenbasis i D h hc hd).hasDerivAt_spectralHeat_backward_apply
      (energyEigenrate i D h) (energyEigenrate_nonneg i D h hd)
      (fun a => C.sourceEmbedding (u a)) (C.sourceEmbedding u')
      (C.sourceEmbedding (g (f (u s)))) hsT hu (C.smooth_square_repr h hc hd (u s))

end IndexTheory.SpinCIndex.SmoothEnergyCore
