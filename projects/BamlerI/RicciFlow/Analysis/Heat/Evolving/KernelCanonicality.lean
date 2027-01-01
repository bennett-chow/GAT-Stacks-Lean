/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelCompactDataSolution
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

/-- Two actual kernels with the same bounded compact-data heat solutions agree
pointwise for every positive time after the same initial slice. Smooth compact
test separation takes place on the original possibly noncompact manifold. -/
theorem kernel_eq_of_bounded_compactData_solutions
    {D : RealTimeInterval} (R : SolutionOn (I := I) (M := M) D) (hR : IsSolutionOn R)
    {a b s : ℝ} (has : a ≤ s) (hsb : s ≤ b)
    (hslab : Icc s b ⊆ D.carrier) (hregular : Ioo s b ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc s b, RiemannianMetricComplete (I := I) (R.base.metric t))
    (K K' : KernelFunction M)
    (hK : ContinuousOn (kernelUncurry K) (kernelDomain M a b))
    (hK' : ContinuousOn (kernelUncurry K') (kernelDomain M a b))
    (hU : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      IsHeatSolution R.base.metric s b f (compactDataEvolution R.base.metric K s f) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc s b, ∀ x, |compactDataEvolution R.base.metric K s f t x| ≤ B)
    (hU' : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      IsHeatSolution R.base.metric s b f (compactDataEvolution R.base.metric K' s f) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc s b, ∀ x, |compactDataEvolution R.base.metric K' s f t x| ≤ B) :
    ∀ t ∈ Ioc s b, ∀ x y, K x t y s = K' x t y s := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (R.base.metric s)
  let := riemannianVolumeMeasure_isOpenPosMeasure (R.base.metric s)
  intro t ht x y
  have hc : Continuous (fun z => K x t z s) :=
    hK.comp_continuous (show Continuous (fun z : M => ((t, x), (s, z))) by fun_prop)
      (fun _ => ⟨has, ht.1, ht.2⟩)
  have hc' : Continuous (fun z => K' x t z s) :=
    hK'.comp_continuous (show Continuous (fun z : M => ((t, x), (s, z))) by fun_prop)
      (fun _ => ⟨has, ht.1, ht.2⟩)
  apply congrFun (RicciFlow.Analysis.Integration.Measure.eq_of_smooth_compact_integral_tests
    (I := I) (μ := riemannianVolumeMeasure I M (R.base.metric s)) hc hc' ?_) y
  intro f hf hcf
  obtain ⟨hu, B, _, hB⟩ := hU f hf hcf
  obtain ⟨hv, C, _, hC⟩ := hU' f hf hcf
  have he := RicciFlow.Geometry.Flow.heatSolution_eq_of_bounded_sub_of_complete R hR hsb
    hslab hregular hcomplete hu hv (by
      refine ⟨B + C, fun r hr z => ?_⟩
      exact (abs_sub _ _).trans (add_le_add (hB r hr z) (hC r hr z)))
  simpa only [compactDataEvolution, ite_eq_right ht.1.ne'] using he t ⟨ht.1.le, ht.2⟩ x

/-- The retained kernel is independent of cap choices and subsequences: any two
kernels satisfying the actual bounded compact-data solution conclusions agree on
the entire original positive-gap domain, including the original time endpoints. -/
theorem kernel_eq_on_of_complete_compactData_solutions
    {D : RealTimeInterval} (R : SolutionOn (I := I) (M := M) D) (hR : IsSolutionOn R)
    {a b : ℝ} (hslab : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (I := I) (R.base.metric t))
    (K K' : KernelFunction M)
    (hK : ContinuousOn (kernelUncurry K) (kernelDomain M a b))
    (hK' : ContinuousOn (kernelUncurry K') (kernelDomain M a b))
    (hU : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      ∀ s, a ≤ s → s ≤ b →
      IsHeatSolution R.base.metric s b f (compactDataEvolution R.base.metric K s f) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc s b, ∀ x, |compactDataEvolution R.base.metric K s f t x| ≤ B)
    (hU' : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      ∀ s, a ≤ s → s ≤ b →
      IsHeatSolution R.base.metric s b f (compactDataEvolution R.base.metric K' s f) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc s b, ∀ x, |compactDataEvolution R.base.metric K' s f t x| ≤ B) :
    EqOn (kernelUncurry K) (kernelUncurry K') (kernelDomain M a b) := by
  intro z hz
  have hsb := hz.2.1.le.trans hz.2.2
  exact kernel_eq_of_bounded_compactData_solutions R hR hz.1 hsb
    (fun r hr => hslab ⟨hz.1.trans hr.1, hr.2⟩)
    (fun r hr => hregular ⟨hz.1.trans_lt hr.1, hr.2⟩)
    (fun r hr => hcomplete r ⟨hz.1.trans hr.1, hr.2⟩) K K' hK hK'
    (fun f hf hc => hU f hf hc z.2.1 hz.1 hsb)
    (fun f hf hc => hU' f hf hc z.2.1 hz.1 hsb)
    z.1.1 ⟨hz.2.1, hz.2.2⟩ z.1.2 z.2.2

end RicciFlow.Analysis.Heat.Evolving
