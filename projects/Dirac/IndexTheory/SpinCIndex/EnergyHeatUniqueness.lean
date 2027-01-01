import IndexTheory.SpinCIndex.EnergyGenerator
import IndexTheory.SpinCIndex.HeatUniqueness

/-!
# Initial-value uniqueness for the original smooth Dirac-square equation

An actual smooth-section curve solving the original equation in L² has the
same Hilbert image as the original heat family. This supplies an independent
comparison route for geometric heat constructions; it does not assert that
such a geometric solution has already been constructed.
-/

noncomputable section

open ContinuousLinearMap Filter Set
open scoped Topology

namespace IndexTheory.SpinCIndex.SmoothEnergyCore

variable {E E' V H F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {i : V →L[ℂ] H} {D : V →L[ℂ] F} {f : E →ₗ[ℂ] E'} {g : E' →ₗ[ℂ] E}

/-- A geometric smooth solution of the SAME Dirac-square heat equation with
both one-sided Hilbert limits equals the original analytic heat evolution. -/
theorem eq_energyHeat_of_smooth_heat_equation (C : SmoothEnergyCore i D f g)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i)
    (u : ℝ → E) (u₀ uT : H) {T : ℝ} (hT : 0 < T)
    (hu : ∀ s ∈ Ioo 0 T, HasDerivAt (fun a => C.sourceEmbedding (u a))
      (-C.sourceEmbedding (g (f (u s)))) s)
    (h0 : Tendsto (fun a => C.sourceEmbedding (u a)) (𝓝[>] 0) (𝓝 u₀))
    (h1 : Tendsto (fun a => C.sourceEmbedding (u a)) (𝓝[<] T) (𝓝 uT)) :
    uT = energyHeat i D h hc hd T.toNNReal u₀ := by
  exact (energyEigenbasis i D h hc hd).eq_spectralHeat_of_graph_heat_equation
    (energyEigenrate i D h) (energyEigenrate_nonneg i D h hd)
    (fun a => C.sourceEmbedding (u a)) (fun a => C.sourceEmbedding (g (f (u a))))
    u₀ uT hT hu (fun s _ => C.smooth_square_repr h hc hd (u s)) h0 h1

end IndexTheory.SpinCIndex.SmoothEnergyCore
