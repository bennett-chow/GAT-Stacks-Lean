/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelSmoothConsumer
import RicciFlow.Analysis.Heat.Evolving.TerminalDensityConsumer
import RicciFlow.Geometry.Flow.RicciFlow.Interval
import RicciFlow.Analysis.Heat.Evolving.KernelRicciEquation

/-! # Conservative adjoint kernel laws on possibly noncompact manifolds

These are actual geometric analytic laws. They do not assert existence,
Harnack, diagonal asymptotics, or pseudolocality. Compact-test weak convergence
is sufficient; no integrability of arbitrary unbounded continuous data is claimed.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The conservative Ricci-adjoint laws used by local density consumers.
All quantities are computed with the supplied metric and the same kernel. -/
structure IsConservativeAdjointKernel (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ)
    (K : KernelFunction M) : Prop where
  smooth : KernelSmoothOn (I := I) K a b
  positive : ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x y, 0 < K x t y s
  adjoint : ∀ s t, a < s → s < t → t ≤ b → ∀ x y,
    HasDerivAt (fun r => K x t y r)
      (-laplacian (LeviCivita (g s)) (g s) (fun z => K x t z s) y +
        metricScalarAt (g s) y * K x t y s) s
  integrableEarlier : ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x,
    Integrable (fun y => K x t y s) (riemannianVolumeMeasure I M (g s))
  mass : ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x,
    (∫ y, K x t y s ∂riemannianVolumeMeasure I M (g s)) = 1
  weakEarlier : ∀ t ∈ Ioc a b, ∀ x, ∀ φ : M → ℝ, Continuous φ → HasCompactSupport φ →
    Tendsto (fun s => ∫ y, K x t y s * φ y ∂riemannianVolumeMeasure I M (g s))
      (𝓝[Ico a t] t) (𝓝 (φ x))

/-- Every full compact Ricci heat kernel supplies the same conservative adjoint
laws; the complete interface retains only the tests its consumers use. -/
theorem IsEvolvingHeatKernel.toConservativeAdjointKernel [CompactSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hab : a < b)
    (hg : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Icc a b)) :
    IsConservativeAdjointKernel g a b K := by
  let S : DifferentialGeometry.PDE.RicciFlow.SolutionOn (I := I) (M := M)
      (RealTimeInterval.closed a b hab.le) :=
    { base.metric := g }
  have hS : DifferentialGeometry.PDE.RicciFlow.IsSolutionOn S :=
    hg.isSolutionOn (uniqueDiffOn_Icc hab)
  refine ⟨hK.smooth, hK.positive, ?_, ?_, hK.mass, fun t ht x φ hφ _ =>
    hK.weakEarlier t ht x φ hφ⟩
  · intro s t has hst htb x y
    have hs : s ∈ Ioo a b := ⟨has, hst.trans_le htb⟩
    have hd := (hK.adjoint s t has.le hst htb x y).hasDerivAt (Icc_mem_nhds has hst)
    have hr := RicciFlow.Geometry.Flow.volumeRateWithin_eq_neg_scalar S hS hs hs y
    change volumeRateWithin g a b s y = -metricScalarAt (g s) y at hr
    simpa only [hr, sub_neg_eq_add, neg_mul, sliceLaplacian] using hd
  · intro s t has hst htb x
    change Integrable (fun y => K x t y s) (sliceVolume g s)
    simpa only [mul_one] using hK.integrableEarlier s t has hst htb x
      (fun _ => 1) continuous_const

end RicciFlow.Analysis.Heat.Evolving
