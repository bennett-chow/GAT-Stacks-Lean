/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.HeatTensors.KernelWassersteinLocalSpeed
import RicciFlow.Geometry.Flow.RicciFlow.SuperRicci

/-! The heat-kernel Wasserstein speed identity for an actual Ricci flow. -/

noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry RicciFlow.Geometry.Flow
open scoped Manifold ContDiff Topology

namespace RicciFlow.HeatTensors

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The squared metric speed of the heat embedding is exactly its constructed
transport tensor for an actual Ricci flow. Both heat times are fixed, and the
limit holds at every parameter of every smooth source curve. -/
theorem ricci_tendsto_kernelWasserstein_sq_div_sq
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (hreg : Ioo s t ⊆ D.regular)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (ε : ℝ) :
    Tendsto (fun h => (riemannianWassersteinTwo (S.base.metric s)
      (conjugateKernelProbability S.base.metric K hK has hst.le htb (γ (ε + h)))
      (conjugateKernelProbability S.base.metric K hK has hst.le htb (γ ε))).toReal ^ 2 / h ^ 2)
      (𝓝[≠] 0) (𝓝 (kernelWassersteinForm hK has hst htb hg
        (superRicci_of_isSolutionOn S hS hreg) (γ ε)
        (mfderiv 𝓘(ℝ, ℝ) I γ ε 1) (mfderiv 𝓘(ℝ, ℝ) I γ ε 1))) :=
  tendsto_kernelWasserstein_sq_div_sq hK has hst htb hg
    (superRicci_of_isSolutionOn S hS hreg) γ hγ ε

/-- The Ricci-flow pullback identity for curves smooth only on a neighborhood
of the parameter, in particular on any open parameter interval. -/
theorem ricci_tendsto_kernelWasserstein_sq_div_sq_of_contMDiffOn
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (hreg : Ioo s t ⊆ D.regular)
    (γ : ℝ → M) {U : Set ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ U)
    (ε : ℝ) (hU : U ∈ 𝓝 ε) :
    Tendsto (fun h => (riemannianWassersteinTwo (S.base.metric s)
      (conjugateKernelProbability S.base.metric K hK has hst.le htb (γ (ε + h)))
      (conjugateKernelProbability S.base.metric K hK has hst.le htb (γ ε))).toReal ^ 2 / h ^ 2)
      (𝓝[≠] 0) (𝓝 (kernelWassersteinForm hK has hst htb hg
        (superRicci_of_isSolutionOn S hS hreg) (γ ε)
        (mfderiv 𝓘(ℝ, ℝ) I γ ε 1) (mfderiv 𝓘(ℝ, ℝ) I γ ε 1))) :=
  tendsto_kernelWasserstein_sq_div_sq_of_contMDiffOn hK has hst htb hg
    (superRicci_of_isSolutionOn S hS hreg) γ hγ ε hU

end RicciFlow.HeatTensors
