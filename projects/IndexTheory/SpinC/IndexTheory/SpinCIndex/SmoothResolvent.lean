import IndexTheory.SpinCIndex.SmoothEnergyCore

/-!
# The same resolvent inverts the original shifted smooth square

This follows from the original Green pairing and smooth-core density, before
any spectral regularity. It keeps graph powers of the original smooth Dirac
square connected to the originally constructed Hilbert resolvent.
-/

noncomputable section

open ContinuousLinearMap

namespace IndexTheory.SpinCIndex.SmoothEnergyCore

variable {𝕜 E E' V H F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E']
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {i : V →L[𝕜] H} {D : V →L[𝕜] F} {f : E →ₗ[𝕜] E'} {g : E' →ₗ[𝕜] E}

/-- The actual energy solution of the original shifted smooth square is the
original form-domain lift. No weak-to-smooth regularity is required. -/
theorem energySolution_shifted_smooth (C : SmoothEnergyCore i D f g)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2) (s : E) :
    energySolution i D h (C.sourceEmbedding (s + g (f s))) = C.lift s := by
  apply energySolution_unique
  have he : (fun v : V => inner 𝕜 (i (C.lift s)) (i v) +
      inner 𝕜 (D (C.lift s)) (D v)) ∘ C.lift =
      (fun v : V => inner 𝕜 (C.sourceEmbedding (s + g (f s))) (i v)) ∘ C.lift := by
    funext x
    simp only [Function.comp_apply, C.inclusion_eq, C.differential_eq,
      C.sourceEmbedding.inner_map_map, C.targetEmbedding.inner_map_map,
      inner_add_left, C.inner_comp_eq]
  have hh := C.denseRange.equalizer
    ((continuous_const.inner i.continuous).add (continuous_const.inner D.continuous))
    (continuous_const.inner i.continuous) he
  exact congrFun hh

/-- The original Hilbert resolvent is a left inverse of the original smooth
shifted square, through the same faithful L² inclusion. -/
theorem energyResolvent_shifted_smooth (C : SmoothEnergyCore i D f g)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2) (s : E) :
    energyResolvent i D h (C.sourceEmbedding ((g.comp f + (LinearMap.id : E →ₗ[𝕜] E)) s)) =
      C.sourceEmbedding s := by
  rw [energyResolvent_apply]
  have he : (g.comp f + (LinearMap.id : E →ₗ[𝕜] E)) s = s + g (f s) := by simp [add_comm]
  rw [he, C.energySolution_shifted_smooth h, C.inclusion_eq]

/-- Every finite graph power of the SAME original smooth square is inverted
by the corresponding power of the SAME energy resolvent. -/
theorem energyResolvent_pow_shifted_smooth (C : SmoothEnergyCore i D f g)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (p : ℕ) (s : E) :
    (energyResolvent i D h ^ p) (C.sourceEmbedding ((g.comp f + (LinearMap.id : E →ₗ[𝕜] E)) ^ p $ s)) =
      C.sourceEmbedding s := by
  induction p generalizing s with
  | zero => rfl
  | succ p ih =>
    rw [pow_succ, pow_succ']
    change (energyResolvent i D h ^ p)
      (energyResolvent i D h (C.sourceEmbedding
        ((g.comp f + (LinearMap.id : E →ₗ[𝕜] E)) (((g.comp f + (LinearMap.id : E →ₗ[𝕜] E)) ^ p) s)))) = _
    rw [C.energyResolvent_shifted_smooth h, ih]

end IndexTheory.SpinCIndex.SmoothEnergyCore
