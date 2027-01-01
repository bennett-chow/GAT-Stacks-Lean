/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelCanonicality
import RicciFlow.Analysis.Heat.Evolving.KernelRestriction
import RicciFlow.Geometry.Flow.RicciFlow.KernelHeatUniqueness
import RicciFlow.Analysis.Integration.Measure.SmoothCompactSeparation
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # Canonicality from the actual bounded compact-data heat solutions -/
noncomputable section
open Set Filter Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An independently constructed kernel on a smaller original closed slab
agrees with the restriction of the larger-slab kernel. The actual compact-data
solutions and their bounds restrict in time before complete heat uniqueness is
used; no extension of the flow or arbitrary initial distributional class is assumed. -/
theorem kernel_time_restriction_of_complete_compactData_solutions
    {D : RealTimeInterval} (R : SolutionOn (I := I) (M := M) D) (hR : IsSolutionOn R)
    {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b)
    (hslab : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (I := I) (R.base.metric t))
    (K K' : KernelFunction M)
    (hK : ContinuousOn (kernelUncurry K) (kernelDomain M a b))
    (hK' : ContinuousOn (kernelUncurry K') (kernelDomain M c d))
    (hU : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      ∀ s, a ≤ s → s ≤ b →
      IsHeatSolution R.base.metric s b f (compactDataEvolution R.base.metric K s f) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc s b, ∀ x, |compactDataEvolution R.base.metric K s f t x| ≤ B)
    (hU' : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      ∀ s, c ≤ s → s ≤ d →
      IsHeatSolution R.base.metric s d f (compactDataEvolution R.base.metric K' s f) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc s d, ∀ x, |compactDataEvolution R.base.metric K' s f t x| ≤ B) :
    EqOn (kernelUncurry K) (kernelUncurry K') (kernelDomain M c d) := by
  apply kernel_eq_on_of_complete_compactData_solutions R hR
    (fun t ht => hslab ⟨hac.trans ht.1, ht.2.trans hdb⟩)
    (fun t ht => hregular ⟨hac.trans_lt ht.1, ht.2.trans_le hdb⟩)
    (fun t ht => hcomplete t ⟨hac.trans ht.1, ht.2.trans hdb⟩) K K'
    (hK.mono (kernelDomain_mono hac hdb)) hK' _ hU'
  intro f hf hc s hcs hsd
  obtain ⟨hu, B, hB, hb⟩ := hU f hf hc s (hac.trans hcs) (hsd.trans hdb)
  exact ⟨hu.restrict_terminal hdb, B, hB, fun t ht x => hb t ⟨ht.1, ht.2.trans hdb⟩ x⟩

end RicciFlow.Analysis.Heat.Evolving
