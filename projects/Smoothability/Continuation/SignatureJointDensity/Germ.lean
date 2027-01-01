import Continuation.DiracNormalDensity.NormalizedDensity

/-! The original parametric metric densities depend only on the relevant map germs. -/
noncomputable section
open Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : SmoothRiemannianMetric I M) {Φ Ψ : E → M} {v : E}

/-- The original metric Gram matrix is unchanged by changing the map away from the point. -/
theorem paramGramMatrix_congr_of_eventuallyEq (h : Φ =ᶠ[𝓝 v] Ψ) :
    paramGramMatrix g Φ v = paramGramMatrix g Ψ v := by
  ext i j
  have hd : (mfderiv 𝓘(ℝ, E) I Φ v : E →L[ℝ] E) = mfderiv 𝓘(ℝ, E) I Ψ v := by
    ext w
    exact congrArg (fun A : E →L[ℝ] E => A w) (h.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := I))
  simp only [paramGramMatrix_apply, hd]
  rw [h.eq_of_nhds]

/-- The original parametric density is determined by the map germ, including its value. -/
theorem paramDensity_congr_of_eventuallyEq (h : Φ =ᶠ[𝓝 v] Ψ) :
    paramDensity g Φ v = paramDensity g Ψ v := by
  rw [paramDensity_apply, paramDensity_apply, paramGramMatrix_congr_of_eventuallyEq g h]

/-- Normalized densities agree when the maps agree near both the point and the origin. -/
theorem normalizedParamDensity_congr_of_eventuallyEq
    (hv : Φ =ᶠ[𝓝 v] Ψ) (h₀ : Φ =ᶠ[𝓝 (0 : E)] Ψ) :
    normalizedParamDensity g Φ v = normalizedParamDensity g Ψ v := by
  rw [normalizedParamDensity_apply, normalizedParamDensity_apply,
    paramDensity_congr_of_eventuallyEq g hv, paramDensity_congr_of_eventuallyEq g h₀]

end DifferentialGeometry.Integral.Measure
