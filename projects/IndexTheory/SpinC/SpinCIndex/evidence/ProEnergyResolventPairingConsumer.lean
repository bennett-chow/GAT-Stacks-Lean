import IndexTheory.SpinCIndex.SmoothEnergyCore

/-! The original variational resolvent equation in transpose pairing order. -/

noncomputable section
open ContinuousLinearMap
namespace IndexTheory.SpinCIndex.ProEnergyResolventPairingConsumer

variable {V H F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The actual first Dirac derivative of the energy solution satisfies the
shifted transpose equation against every original form-domain test. -/
private theorem energySolution_transpose_equation (i : V →L[ℂ] H) (D : V →L[ℂ] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (f : H) (v : V) :
    inner ℂ (D v) (D (energySolution i D h f)) =
      inner ℂ (i v) (f - i (energySolution i D h f)) := by
  have hs := congrArg (starRingEnd ℂ) (energySolution_spec i D h f v)
  simp only [map_add, inner_conj_symm] at hs
  rw [inner_sub_right]
  exact eq_sub_of_add_eq' hs

/-- The transpose equation in retained smooth source and target embeddings.
The equalities identify the SAME maps and are discharged by concrete cores. -/
theorem smoothEnergySolution_transpose_equation
    {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    {f : E →ₗ[ℂ] E'} {g : E' →ₗ[ℂ] E}
    (i : V →L[ℂ] H) (D : V →L[ℂ] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (C : SmoothEnergyCore i D f g)
    (e : E →ₗᵢ[ℂ] H) (e' : E' →ₗᵢ[ℂ] F)
    (hi : C.sourceEmbedding = e) (hD : C.targetEmbedding = e')
    (u : H) (s : E) :
    inner ℂ (e' (f s)) (D (energySolution i D h u)) =
      inner ℂ (e s) (u - i (energySolution i D h u)) := by
  simpa only [C.inclusion_eq, C.differential_eq, hi, hD] using
    energySolution_transpose_equation i D h u (C.lift s)

#check @smoothEnergySolution_transpose_equation
#print axioms smoothEnergySolution_transpose_equation

end IndexTheory.SpinCIndex.ProEnergyResolventPairingConsumer
