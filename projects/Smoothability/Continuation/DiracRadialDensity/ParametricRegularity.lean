import Continuation.DiracNormalDensity.JointDensity
import Continuation.DiracNormalDensity.ParametricPositivity

/-! Regularity of the same metric density at an immersion point. -/
noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The original parametric metric density loses one derivative at an immersion point. -/
theorem contDiffAt_paramDensity_of_injective (g : SmoothRiemannianMetric I M)
    {Φ : E → M} {x : E} {n : ℕ∞}
    (hΦ : ContMDiffAt 𝓘(ℝ, E) I ((n : ℕ∞ω) + 1) Φ x)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, E) I Φ x)) :
    ContDiffAt ℝ n (paramDensity g Φ) x := by
  have hdet := paramGramMatrix_det_pos_of_injective g Φ hinj
  have hp : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) I ((n : ℕ∞ω) + 1)
      (Function.uncurry (fun _ : E => Φ)) (0, x) := hΦ.comp _ contMDiffAt_snd
  have hd := contMDiffAt_paramDensity_joint g (IP := 𝓘(ℝ, E)) hp hdet.ne'
  exact (hd.comp x (contMDiffAt_const.prodMk contMDiffAt_id)).contDiffAt

end DifferentialGeometry.Integral.Measure
