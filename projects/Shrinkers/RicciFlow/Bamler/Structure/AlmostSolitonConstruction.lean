/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostSolitonIdentities
import RicciFlow.Geometry.Flow.RicciFlow.HeatKernel
import RicciFlow.Analysis.Heat.Evolving.CompactKernel

/-! # Weighted almost-soliton identities for the constructed heat kernel -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- All five weighted almost-soliton identities for the canonical heat
kernel constructed from a compact Ricci flow on a regular-time slab.
Kernel existence and metric-family regularity are discharged here. -/
theorem compactHeatKernel_almost_soliton_identities
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a T : ℝ} (haT : a < T) (hJ : Icc a T ⊆ J.regular) :
    let hg := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
    let K := compactHeatKernel S.base.metric haT hg
    ∀ (δ ε r α Y : ℝ) (p : M),
      IsAlmostSelfsimilar S K T δ r p → a ≤ splittingStart T δ r →
      ε ∈ Ioo (0 : ℝ) 1 →
      δ ≤ almostSolitonIdentitiesThreshold (Module.finrank ℝ E) Y ε →
      α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))) →
      -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p →
    let f := fun t => kernelPotential S.base.metric K t T p
    let W := pointedNashEntropy S.base.metric K (T - r ^ 2) T p
    let band := Icc (splittingStart T ε r) (splittingEnd T ε r)
    (∫ t in band, ∫ x, (T - t) * kernelSolitonDefectSq S.base.metric K t T p x *
      Real.exp (α * f t x) ∂conjugateKernelMeasure S.base.metric K T p t) ≤ ε ∧
    (r⁻¹ ^ 2 * (∫ t in band, ∫ x,
      |(T - t) * (-normGradSqFun (S.base.metric t) (f t) x +
        laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) (f t) x) +
          f t x - (Module.finrank ℝ E : ℝ) / 2 - W| * Real.exp (α * f t x)
            ∂conjugateKernelMeasure S.base.metric K T p t) ≤ ε) ∧
    (r⁻¹ ^ 2 * (∫ t in band, ∫ x,
      |deriv (fun s => (T - s) * f s x) t -
        sliceLaplacian S.base.metric t (fun y => (T - t) * f t y) x +
          (Module.finrank ℝ E : ℝ) / 2 + W| * Real.exp (α * f t x)
            ∂conjugateKernelMeasure S.base.metric K T p t) ≤ ε) ∧
    (r⁻¹ ^ 2 * (∫ t in band, ∫ x,
      |-(T - t) * (normGradSqFun (S.base.metric t) (f t) x +
        metricScalarAt (S.base.metric t) x) + f t x - W| * Real.exp (α * f t x)
          ∂conjugateKernelMeasure S.base.metric K T p t) ≤ ε) ∧
    ∀ t ∈ band, (∫ x,
      |(T - t) * (2 * laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) (f t) x -
        normGradSqFun (S.base.metric t) (f t) x + metricScalarAt (S.base.metric t) x) +
          f t x - (Module.finrank ℝ E : ℝ) - W| * Real.exp (α * f t x)
            ∂conjugateKernelMeasure S.base.metric K T p t) ≤ ε := by
  let hg := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hK := isEvolvingHeatKernel_compactHeatKernel S.base.metric haT hg
  dsimp only
  intro δ ε r α Y p h ha hε hsmall hα hanchor
  exact h.almost_soliton_identities hS hK hg ha le_rfl
    (Ioo_subset_Icc_self.trans hJ) (hJ.trans J.regular_subset) hε hsmall hα hanchor

end RicciFlow.Bamler.Structure
