/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedScalarSolitonIntegral

/-! # Continuity of the actual fourth scalar soliton error integral -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The moving integral of the actual fourth scalar defect is continuous
at every interior earlier time. The anchor and exponent may be arbitrary
real numbers; no entropy bound, selfsimilarity or connectedness is needed. -/
theorem integral_exp_kernelPotential_fourth_scalar_error_continuousOn
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b) (hTb : T ≤ b)
    (hcarrier : Ioo a T ⊆ J.carrier) (p : M) (W α : ℝ) :
    ContinuousOn (fun t => ∫ x,
      |-(T - t) * (normGradSqFun (S.base.metric t)
        (kernelPotential S.base.metric K t T p) x + metricScalarAt (S.base.metric t) x) +
        kernelPotential S.base.metric K t T p x - W| *
          Real.exp (α * kernelPotential S.base.metric K t T p x)
            ∂conjugateKernelMeasure S.base.metric K T p t) (Ioo a T) := by
  have hh := integral_exp_kernelPotential_scalar_soliton_error_continuousOn
    S hS hK hg hTb hcarrier p W 2 α
  apply hh.congr
  intro t _
  apply integral_congr_ae
  filter_upwards with x
  congr 2
  unfold perelmanDifferentialBracket kernelSolitonTrace
  ring

end RicciFlow.Bamler.Entropy
