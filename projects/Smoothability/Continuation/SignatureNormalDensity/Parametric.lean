import Continuation.DiracRadialDensity.ParametricRegularity

/-! Regularity and positivity of the original parametric Gram matrix and density. -/
noncomputable section
open Bundle Set
open scoped Manifold ContDiff Matrix.Norms.Elementwise
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual Gram matrix loses one derivative, without requiring immersion. -/
theorem contDiffAt_paramGramMatrix (g : SmoothRiemannianMetric I M)
    {Φ : E → M} {x : E} {n : ℕ∞}
    (hΦ : ContMDiffAt 𝓘(ℝ, E) I ((n : ℕ∞ω) + 1) Φ x) :
    ContDiffAt ℝ n (paramGramMatrix g Φ) x := by
  have hp : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) I ((n : ℕ∞ω) + 1)
      (Function.uncurry (fun _ : E => Φ)) (0, x) := hΦ.comp _ contMDiffAt_snd
  have h := contMDiffAt_paramGramMatrix_joint g (IP := 𝓘(ℝ, E)) hp
  exact (h.comp x (contMDiffAt_const.prodMk contMDiffAt_id)).contDiffAt

/-- A C1 partial diffeomorphism has positive density on its original source. -/
theorem paramDensity_pos (g : SmoothRiemannianMetric I M)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1) {w : E} (hw : w ∈ Ψ.source) :
    0 < paramDensity g Ψ w :=
  paramDensity_pos_of_injective g Ψ
    ((Ψ.isLocalDiffeomorphAt 𝓘(ℝ, E) I 1 hw).mfderivToContinuousLinearEquiv
      one_ne_zero).injective

end DifferentialGeometry.Integral.Measure
