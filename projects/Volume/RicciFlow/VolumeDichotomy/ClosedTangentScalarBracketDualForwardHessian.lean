/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Geometry.Flow.RicciFlow.ConjugateHeatGradientEnergy
import RicciFlow.Geometry.Operator.Hessian.GradientNorm

/-! # The ordinary forward Hessian budget from the native exact energy law

The genuine original conjugate gradient-energy balance pays this cost
entirely at the initial face. No entropy, scalar error or separate
Hessian budget is assumed.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A genuine forward heat test has its actual ordinary Hessian cost
controlled solely by its initial C1 cap. Integrability is derived on the
same original closed band, with both endpoint traces retained. -/
theorem closedTangent_heat_test_unweighted_hessian_energy
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b c d T C : ℝ} (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hac : a ≤ c) (hcd : c < d) (hdT : d < T) (hTb : T ≤ b)
    (hflow : Ioo c d ⊆ J.regular) (hcarrier : Icc c d ⊆ J.carrier)
    (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc c d ×ˢ univ))
    (hheat : ∀ r ∈ Ioo c d, ∀ y,
      HasDerivAt (fun q => u q y) (sliceLaplacian S.base.metric r (u r) y) r)
    (hgrad : ∀ x, normGradSqFun (S.base.metric c) (u c) x ≤ C) :
    let g := S.base.metric
    let ν (r : ℝ) := conjugateKernelMeasure g K T p r
    let H (r : ℝ) (x : M) := normSq0S (g r) x 2 (hessTensorAt (g r) (u r) x)
    (∀ r ∈ Icc c d, Integrable (H r) (ν r)) ∧
      IntervalIntegrable (fun r => ∫ x, H r x ∂ν r) volume c d ∧
      2*(∫ r in c..d, ∫ x, H r x ∂ν r) ≤ C := by
  intro g ν H
  have htime : Icc c d ⊆ Icc a T := fun r hr => ⟨hac.trans hr.1,hr.2.trans hdT.le⟩
  have hspace (r : ℝ) (hr : r ∈ Icc c d) : Integrable (H r) (ν r) := by
    let : IsProbabilityMeasure (ν r) :=
      hK.isProbabilityMeasure_conjugate (htime hr).1 (htime hr).2 hTb p
    have hur : ContMDiff I 𝓘(ℝ) ∞ (u r) := hu.comp_contMDiff
      (f := fun x : M => (r,x)) (contMDiff_const.prodMk contMDiff_id)
      (fun _ => ⟨hr,mem_univ _⟩)
    exact (normSq_hessTensorAt_contMDiff (g r) hur).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hHc := hessian_energy_continuousOn S hS hK hg hac hcd hdT hTb hcarrier p u hu
  have hHi : IntervalIntegrable (fun r => ∫ x, H r x ∂ν r) volume c d :=
    hHc.intervalIntegrable_of_Icc hcd.le
  have energy := conjugate_heat_gradient_energy S hS hK hg hac hcd.le hdT hTb hflow
    hcarrier p u hu hheat
  let : IsProbabilityMeasure (ν c) :=
    hK.isProbabilityMeasure_conjugate hac (hcd.le.trans hdT.le) hTb p
  have huc : ContMDiff I 𝓘(ℝ) ∞ (u c) := hu.comp_contMDiff
    (f := fun x : M => (c,x)) (contMDiff_const.prodMk contMDiff_id)
    (fun _ => ⟨left_mem_Icc.mpr hcd.le,mem_univ _⟩)
  have hqi : Integrable (fun x => normGradSqFun (g c) (u c) x) (ν c) :=
    (normGradSqFun_contMDiff (g c) huc).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hb := integral_mono hqi (integrable_const C) hgrad
  have hb' : (∫ x, normGradSqFun (g c) (u c) x ∂ν c) ≤ C := by simpa using hb
  have terminal : 0 ≤ ∫ x, normGradSqFun (g d) (u d) x ∂ν d :=
    integral_nonneg (fun x => normGradSqFun_nonneg _ _ _)
  exact ⟨hspace,hHi,by nlinarith only [energy,hb',terminal]⟩

end RicciFlow.VolumeDichotomy
