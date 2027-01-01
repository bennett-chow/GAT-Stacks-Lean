/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketInitialGradientCost
import RicciFlow.Analysis.Heat.Evolving.WeightedProductEnergy

/-! # The actual scalar-defect Laplacian cost

The original conjugate kernel weights every term. The trace inequality and
weighted Cauchy--Schwarz turn the proved Hessian energy into an L1 cost.
No uniform Hessian bound or independently prescribed moving measure is used.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open _root_.RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual scalar error times the absolute test Laplacian is integrable,
and its spacetime cost is controlled by the scalar L1 and Hessian moments.
Smoothness is only relative to the original closed time band. -/
theorem closedTangent_scalar_defect_laplacian_cost
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b c d T : ℝ} (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hac : a ≤ c) (hcd : c < d) (hdT : d < T) (hTb : T ≤ b)
    (hcarrier : Icc c d ⊆ J.carrier) (p : M) (W : ℝ) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc c d ×ˢ univ)) :
    let g := S.base.metric
    let ν (r : ℝ) := conjugateKernelMeasure g K T p r
    let w (r : ℝ) (x : M) := perelmanDifferentialBracket (g r) (T - r)
      (kernelPotential g K r T p) x
    let A (r : ℝ) (x : M) := |W-w r x|
    let D (r : ℝ) := sliceLaplacian g r (u r)
    let H (r : ℝ) (x : M) := normSq0S (g r) x 2 (hessTensorAt (g r) (u r) x)
    (∀ r ∈ Icc c d, Integrable (fun x => A r x*|D r x|) (ν r)) ∧
      IntegrableOn (fun r => ∫ x, A r x*|D r x| ∂ν r) (Icc c d) ∧
      (∫ r in c..d, ∫ x, A r x*|D r x| ∂ν r) ≤
        Real.sqrt (∫ r in c..d, ∫ x, A r x ∂ν r) *
          Real.sqrt ((Module.finrank ℝ E : ℝ)*(∫ r in c..d, ∫ x, A r x*H r x ∂ν r)) := by
  intro g ν w A D H
  have htime : Icc c d ⊆ Icc a T := fun r hr => ⟨hac.trans hr.1,hr.2.trans hdT.le⟩
  have hm := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hw := (kernelPotential_bracket_contMDiffOn_closed_band hK hg hac hdT hTb p).continuousOn
  have hAc : ContinuousOn (Function.uncurry A) (Icc c d ×ˢ univ) :=
    (continuousOn_const.sub hw).abs
  have hDc : ContinuousOn (Function.uncurry D) (Icc c d ×ˢ univ) :=
    (contMDiffOn_laplacian_of_joint_metric_within_normed g hm hu).continuousOn
  have hmoment := closedTangent_bracket_hessian_moment_regular S hS hg hK hac hcd hdT hTb
    hcarrier p u hu (fun z => |W-z|) (continuous_const.sub continuous_id).abs
  have hADc : ContinuousOn (Function.uncurry (fun r x => A r x*D r x^2))
      (Icc c d ×ˢ univ) := by
    intro z hz
    exact (hAc z hz).mul ((hDc z hz).pow 2)
  have hDi := hK.continuousOn_conjugate_moving_integral hg
    (hac.trans_lt (hcd.trans hdT)) hTb p htime
    (fun r x => A r x*D r x^2) hADc
  have hs := weighted_abs_product_time_integrable_and_le_sqrt_energies hK hg hac hcd.le
    hdT hTb p A (fun _ _ => 1) D hAc continuousOn_const hDc (fun _ _ _ => abs_nonneg _)
  simp only [one_mul,one_pow,mul_one] at hs
  have hsp (r : ℝ) (hr : r ∈ Icc c d) : Integrable (fun x => A r x*|D r x|) (ν r) := by
    let : IsProbabilityMeasure (ν r) := hK.isProbabilityMeasure_conjugate
      (htime hr).1 (htime hr).2 hTb p
    have has : Continuous (A r) := hAc.comp_continuous
      (f := fun x : M => (r,x)) (continuous_const.prodMk continuous_id)
      (fun _ => ⟨hr,mem_univ _⟩)
    have hds : Continuous (D r) := hDc.comp_continuous
      (f := fun x : M => (r,x)) (continuous_const.prodMk continuous_id)
      (fun _ => ⟨hr,mem_univ _⟩)
    have hc : Continuous (fun x => A r x*|D r x|) := has.mul hds.abs
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpoint (r : ℝ) (hr : r ∈ Icc c d) :
      (∫ x, A r x*D r x^2 ∂ν r) ≤ (Module.finrank ℝ E : ℝ)*(∫ x, A r x*H r x ∂ν r) := by
    let : IsProbabilityMeasure (ν r) := hK.isProbabilityMeasure_conjugate
      (htime hr).1 (htime hr).2 hTb p
    have hur : ContMDiff I 𝓘(ℝ) ∞ (u r) := hu.comp_contMDiff
      (f := fun x : M => (r,x)) (contMDiff_const.prodMk contMDiff_id)
      (fun _ => ⟨hr,mem_univ _⟩)
    have hc : Continuous (fun x => A r x*D r x^2) := hADc.comp_continuous
      (f := fun x : M => (r,x)) (continuous_const.prodMk continuous_id)
      (fun _ => ⟨hr,mem_univ _⟩)
    have hi := hc.integrable_of_hasCompactSupport (μ := ν r) (HasCompactSupport.of_compactSpace _)
    have hh := integral_mono hi ((hmoment.1 r hr).const_mul (Module.finrank ℝ E : ℝ))
      (fun x => by
        have trace := laplacian_sq_le_dim_mul_normSq_hessTensorAt (g r) hur x
        change A r x*D r x^2 ≤ (Module.finrank ℝ E : ℝ)*(A r x*H r x)
        calc
          _ ≤ A r x*((Module.finrank ℝ E : ℝ)*H r x) :=
            mul_le_mul_of_nonneg_left trace (abs_nonneg _)
          _ = _ := by ring)
    simpa only [integral_const_mul] using hh
  have hiD : IntervalIntegrable (fun r => ∫ x, A r x*D r x^2 ∂ν r) volume c d :=
    hDi.intervalIntegrable_of_Icc hcd.le
  have hiH : IntervalIntegrable (fun r => (Module.finrank ℝ E : ℝ)*
      (∫ x, A r x*H r x ∂ν r)) volume c d :=
    (hmoment.2.intervalIntegrable_of_Icc hcd.le).const_mul _
  have htrace := intervalIntegral.integral_mono_on hcd.le hiD hiH hpoint
  rw [intervalIntegral.integral_const_mul] at htrace
  exact ⟨hsp,hs.1,hs.2.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt htrace) (Real.sqrt_nonneg _))⟩

/-- The literal scalar-Laplacian cost is bounded by the original scalar
error and an initial C1 bound. No Hessian moment is an input. -/
theorem closedTangent_scalar_defect_laplacian_cost_of_initial_gradient_bound
    [NeZero (Module.finrank ℝ E)]
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b c d T C δ : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hac : a ≤ c) (hcd : c < d) (hdT : d < T) (hTb : T ≤ b)
    (hcarrier : Icc c d ⊆ J.carrier) (p : M) (W : ℝ) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc c d ×ˢ univ))
    (hheat : ∀ r ∈ Ioo c d, ∀ y,
      HasDerivAt (fun q => u q y) (sliceLaplacian S.base.metric r (u r) y) r)
    (hC : 0 ≤ C) (hgrad : ∀ x, normGradSqFun (S.base.metric c) (u c) x ≤ C)
    (herror : ∀ r ∈ Icc c d,
      (∫ x, |perelmanDifferentialBracket (S.base.metric r) (T - r)
        (kernelPotential S.base.metric K r T p) x - W|
          ∂conjugateKernelMeasure S.base.metric K T p r) ≤ δ) :
    let g := S.base.metric
    let ν (r : ℝ) := conjugateKernelMeasure g K T p r
    let w (r : ℝ) (x : M) := perelmanDifferentialBracket (g r) (T - r)
      (kernelPotential g K r T p) x
    let A (r : ℝ) (x : M) := |W-w r x| *|sliceLaplacian g r (u r) x|
    (∀ r ∈ Icc c d, Integrable (A r) (ν r)) ∧
      IntegrableOn (fun r => ∫ x, A r x ∂ν r) (Icc c d) ∧
      (∫ r in c..d, ∫ x, A r x ∂ν r) ≤
        Real.sqrt (δ*(d-c))*
          Real.sqrt ((Module.finrank ℝ E : ℝ)*C*(2*|W|+δ)/2) := by
  intro g ν w A
  have hc := closedTangent_scalar_defect_laplacian_cost S hS hg hK hac hcd hdT hTb
    hcarrier p W u hu
  have hh := closedTangent_scalar_defect_hessian_energy_of_initial_gradient_bound
    S hS hflow hg hK hac hcd.le hdT hTb hcarrier p W u hu hheat hC hgrad
  have htime : Icc c d ⊆ Icc a T := fun r hr => ⟨hac.trans hr.1,hr.2.trans hdT.le⟩
  have hw := (kernelPotential_bracket_contMDiffOn_closed_band hK hg hac hdT hTb p).continuousOn
  have hF := hK.continuousOn_conjugate_moving_integral hg
    (hac.trans_lt (hcd.trans hdT)) hTb p htime
    (fun r x => |W-w r x|) (continuousOn_const.sub hw).abs
  have hJ : (∫ r in c..d, ∫ x, |W-w r x| ∂ν r) ≤ δ*(d-c) := by
    have hb := intervalIntegral.integral_mono_on (μ := volume) hcd.le
      (hF.intervalIntegrable_of_Icc hcd.le) (intervalIntegrable_const)
      (fun r hr => by simpa only [abs_sub_comm] using herror r hr)
    simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm] using hb
  have hH : (Module.finrank ℝ E : ℝ)*
      (∫ r in c..d, ∫ x, |W-w r x| *
        normSq0S (g r) x 2 (hessTensorAt (g r) (u r) x) ∂ν r) ≤
          (Module.finrank ℝ E : ℝ)*C*(2*|W|+δ)/2 := by
    have hb := hh.2.2.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (herror c (left_mem_Icc.mpr hcd.le))) hC)
    have he : (∫ r in c..d, ∫ x, |W-w r x| *
        normSq0S (g r) x 2 (hessTensorAt (g r) (u r) x) ∂ν r) ≤ C*(2*|W|+δ)/2 := by
      linarith only [hb]
    have hn := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E))
    convert hn using 1; ring
  exact ⟨hc.1,hc.2.1,hc.2.2.trans (mul_le_mul (Real.sqrt_le_sqrt hJ)
    (Real.sqrt_le_sqrt hH) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))⟩

end RicciFlow.VolumeDichotomy
