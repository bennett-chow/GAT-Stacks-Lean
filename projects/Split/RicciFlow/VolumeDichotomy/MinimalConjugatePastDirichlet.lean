/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.MinimalConjugatePastComparison
import RicciFlow.VolumeDichotomy.DirichletComparison

/-! # Finite Dirichlet comparison survives the strict-past Dirac extension -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Preserve the actual weights and compact domains. The measurable kernel is
extended by the pole Dirac measure, including the unconstrained row at zero. -/
def DirichletDensityExhaustion.pastDirac
    (κ : M → Kernel ℝ M) (e : DirichletDensityExhaustion (fun x t => κ x t)) :
    DirichletDensityExhaustion (fun x t => pastDiracKernel (κ x) x t) where
  kernel x := pastDiracKernel (e.kernel x) x
  sfinite x := by
    let : IsSFiniteKernel (e.kernel x) := e.sfinite x
    dsimp only [pastDiracKernel]
    infer_instance
  kernel_eq x t ht := by
    by_cases hneg : t < 0
    · rw [pastDiracKernel_apply_of_neg _ _ hneg,pastDiracKernel_apply_of_neg _ _ hneg]
      exact e.kernel_eq x t hneg.le
    · have hz : t = 0 := le_antisymm ht (le_of_not_gt hneg)
      subst t
      simp only [pastDiracKernel,Kernel.piecewise_apply,mem_Iio,lt_self_iff_false,ite_false]
  weight := e.weight
  measurable := e.measurable
  monotone := e.monotone
  supremum := e.supremum
  domain := e.domain
  compact := e.compact
  support := e.support

/-- The zero-time row never contributes to the source time integral. Thus the
same actual finite weights satisfy the same finite comparison after extension. -/
theorem FiniteDirichletSourceComparisonStatement.pastDirac
    (κ : M → Kernel ℝ M) (e : DirichletDensityExhaustion (fun x t => κ x t))
    (H : FiniteDirichletSourceComparisonStatement hn (fun x t => κ x t) e) :
    FiniteDirichletSourceComparisonStatement hn
      (fun x t => pastDiracKernel (κ x) x t) (e.pastDirac κ) := by
  intro x s hs U Q hU hQ hspace hU0 hQ0 hpde n
  have hbound := H x s hs U Q hU hQ hspace hU0 hQ0 hpde n
  have htime : (fun t => ∫⁻ y, e.weight x n t y*ENNReal.ofReal (Q t y) ∂κ x t)
      =ᵐ[volume.restrict (Icc s 0)]
      (fun t => ∫⁻ y, e.weight x n t y*ENNReal.ofReal (Q t y)
        ∂pastDiracKernel (κ x) x t) := by
    filter_upwards [ae_strict_past_on_closed_to_zero s] with t ht
    rw [pastDiracKernel_apply_of_neg _ _ ht]
  change (∫⁻ y, e.weight x n s y*ENNReal.ofReal (U s y) ∂pastDiracKernel (κ x) x s)+
    (∫⁻ t in Icc s 0, ∫⁻ y, e.weight x n t y*ENNReal.ofReal (Q t y)
      ∂pastDiracKernel (κ x) x t) ≤ ENNReal.ofReal (U 0 x)
  rw [pastDiracKernel_apply_of_neg _ _ hs,← lintegral_congr_ae htime]
  exact hbound

end RicciFlow.VolumeDichotomy
