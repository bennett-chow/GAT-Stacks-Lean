/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelMassRegularity
import RicciFlow.Analysis.Heat.Evolving.ConstantHeatSolution
import RicciFlow.Geometry.Flow.RicciFlow.KernelHeatUniqueness

/-! # Conservation of the actual original kernel mass by complete heat uniqueness -/
noncomputable section
open Set Filter Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual earlier-variable mass of the retained local kernel is one on a
complete Ricci flow. The actual mass heat equation and both endpoint continuity
laws are proved before bounded uniqueness is applied; no composition, positivity
beyond nonnegativity, or conservation premise occurs. -/
theorem kernel_earlier_mass_eq_one_of_complete
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s : ℝ} (has : a ≤ s) (hsb : s ≤ b)
    (hslab : Icc s b ⊆ D.carrier) (hregular : Ioo s b ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc s b, RiemannianMetricComplete (I := I) (S.base.metric t))
    (hg : LocallySmoothOn S.base.metric (Icc a b)) (K : KernelFunction M)
    (hK : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (kernelUncurry K) (kernelDomain M a b))
    (hforward : ∀ t ∈ Ioo s b, ∀ x y, HasDerivWithinAt (fun r => K x r y s)
      (laplacian (LeviCivita (S.base.metric t)) (S.base.metric t)
        (fun z => K z t y s) x) (Icc s b) t)
    (hpos : ∀ t ∈ Ioc s b, ∀ x y, 0 ≤ K x t y s)
    (hmass : ∀ t ∈ Ioc s b, ∀ x,
      Integrable (fun y => K x t y s) (riemannianVolumeMeasure I M (S.base.metric s)) ∧
      (∫ y, K x t y s ∂riemannianVolumeMeasure I M (S.base.metric s)) ≤ 1)
    (hbarrier : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      ∃ B : ℝ, ∀ t ∈ Ioc s b, ∀ x,
        |(∫ y, K x t y s * f y ∂riemannianVolumeMeasure I M (S.base.metric s)) - f x| ≤
          B * (t - s)) :
    ∀ t ∈ Ioc s b, ∀ x,
      (∫ y, K x t y s ∂riemannianVolumeMeasure I M (S.base.metric s)) = 1 := by
  have hu := kernelMassEvolution_isHeatSolution hK hforward hg has hpos hmass hsb hbarrier
  have hv := isHeatSolution_const S.base.metric s b 1
  have he := RicciFlow.Geometry.Flow.heatSolution_eq_of_bounded_sub_of_complete
    S hS hsb hslab hregular hcomplete hu hv (by
      refine ⟨1, ?_⟩
      intro t ht x
      have hb := kernelMassEvolution_mem_Icc hpos (fun t ht x => (hmass t ht x).2) ht x
      change |kernelMassEvolution S.base.metric K s t x - 1| ≤ 1
      exact abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩)
  intro t ht x
  simpa only [kernelMassEvolution, ite_eq_right ht.1.ne'] using he t ⟨ht.1.le, ht.2⟩ x

end RicciFlow.Analysis.Heat.Evolving
