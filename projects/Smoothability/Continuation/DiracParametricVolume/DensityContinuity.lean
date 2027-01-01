import Continuation.DiracNormalDensity.JointDensity

/-! Continuity of the actual parametric metric density on an open parameter domain. -/
noncomputable section
open Bundle Set
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A C¹ parameterization has continuous raw metric density on its open domain. -/
theorem continuousOn_paramDensity (g : SmoothRiemannianMetric I M) {Ψ : E → M}
    {U : Set E} (hU : IsOpen U) (hΨ : ContMDiffOn 𝓘(ℝ, E) I 1 Ψ U) :
    ContinuousOn (paramDensity g Ψ) U := by
  intro v hv
  have hjoint : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) I 1
      (Function.uncurry (fun (_ : E) w => Ψ w)) (v, v) :=
    (hΨ.contMDiffAt (hU.mem_nhds hv)).comp (v, v) contMDiffAt_snd
  have hc := continuousAt_paramDensity_joint g (IP := 𝓘(ℝ, E))
    (Φ := fun (_ : E) w => Ψ w) hjoint
  exact (hc.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

end DifferentialGeometry.Integral.Measure
