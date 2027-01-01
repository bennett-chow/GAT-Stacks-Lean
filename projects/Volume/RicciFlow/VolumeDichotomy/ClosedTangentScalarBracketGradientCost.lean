/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketHeatGradientBound
import RicciFlow.Bamler.Entropy.PointedScalarSolitonRegularity
import RicciFlow.Analysis.Heat.Evolving.WeightedProductEnergy

/-! # The actual scalar-defect gradient pairing cost

This is the first term of Bamler III v2 `eq_nab_square_split`. Every energy
uses the same original kernel and pole. The initial C1 bound is propagated
by the genuine heat equation, and both applications of Cauchy--Schwarz use
the actual moving conjugate measures.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open RicciFlow.Geometry.Metric.Family _root_.RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The scalar error times the absolute kernel-potential/test gradient
pairing is controlled by its L1 mass and the two actual second moments.
No intermediate gradient or integrability bound is assumed. -/
theorem closedTangent_scalar_defect_gradient_pairing_cost
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b c d T C : ℝ} (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hac : a ≤ c) (hcd : c ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (hflow : Ioo c d ⊆ J.regular) (p : M) (W : ℝ) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc c d ×ˢ univ))
    (hheat : ∀ r ∈ Ioo c d, ∀ y,
      HasDerivAt (fun q => u q y) (sliceLaplacian S.base.metric r (u r) y) r)
    (hC : 0 ≤ C) (hgrad : ∀ x, normGradSqFun (S.base.metric c) (u c) x ≤ C) :
    let g := S.base.metric
    let ν (r : ℝ) := conjugateKernelMeasure g K T p r
    let f (r : ℝ) := kernelPotential g K r T p
    let w (r : ℝ) (x : M) := perelmanDifferentialBracket (g r) (T-r) (f r) x
    let A (r : ℝ) (x : M) := |W-w r x|
    let Q (r : ℝ) := normGradSqFun (g r) (f r)
    let G (r : ℝ) (x : M) := (g r).inner x (gradientFun (g r) (f r) x)
      (gradientFun (g r) (u r) x)
    (∀ r ∈ Icc c d, Integrable (fun x => A r x*|G r x|) (ν r)) ∧
      IntegrableOn (fun r => ∫ x, A r x*|G r x| ∂ν r) (Icc c d) ∧
      (∫ r in c..d, ∫ x, A r x*|G r x| ∂ν r) ≤
        Real.sqrt (∫ r in c..d, ∫ x, A r x ∂ν r)*
          Real.sqrt (C*(Real.sqrt (∫ r in c..d, ∫ x, A r x^2 ∂ν r)*
            Real.sqrt (∫ r in c..d, ∫ x, Q r x^2 ∂ν r))) := by
  intro g ν f w A Q G
  have htime : Icc c d ⊆ Icc a T := fun r hr => ⟨hac.trans hr.1,hr.2.trans hdT.le⟩
  have hsub := htime.trans (Icc_subset_Icc le_rfl hTb)
  have hm := hg.contMDiffOn.mono (prod_mono hsub Subset.rfl)
  have hloc : LocallySmoothOn g (Icc c d) :=
    (show LocallySmoothOn g (Icc a b) from hg).mono hsub
  have hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f)
      (Icc c d ×ˢ univ) := (kernelPotential_contMDiffOn_earlier hK hTb p).mono
    (prod_mono (fun r hr => ⟨(htime hr).1,hr.2.trans_lt hdT⟩) Subset.rfl)
  have hw := (kernelPotential_bracket_contMDiffOn_closed_band hK hg hac hdT hTb p).continuousOn
  have hAc : ContinuousOn (Function.uncurry A) (Icc c d ×ˢ univ) :=
    (continuousOn_const.sub hw).abs
  have hQc : ContinuousOn (Function.uncurry Q) (Icc c d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g hm hf).continuousOn
  have hGc : ContinuousOn (Function.uncurry G) (Icc c d ×ˢ univ) :=
    (contMDiffOn_gradient_pairing_family g hloc hf hu).continuousOn
  have hAG2c : ContinuousOn (Function.uncurry (fun r x => A r x*G r x^2))
      (Icc c d ×ˢ univ) := by
    intro z hz
    exact (hAc z hz).mul ((hGc z hz).pow 2)
  have hAQc : ContinuousOn (Function.uncurry (fun r x => A r x*Q r x))
      (Icc c d ×ˢ univ) := by
    intro z hz
    exact (hAc z hz).mul (hQc z hz)
  have hAGc : ContinuousOn (Function.uncurry (fun r x => A r x*|G r x|))
      (Icc c d ×ˢ univ) := by
    intro z hz
    exact (hAc z hz).mul (hGc z hz).abs
  have hc := weighted_abs_product_time_integrable_and_le_sqrt_energies hK hg hac hcd hdT hTb
    p A (fun _ _ => 1) G hAc continuousOn_const hGc (fun _ _ _ => abs_nonneg _)
  simp only [one_mul,one_pow,mul_one] at hc
  have hp := abs_product_time_integrable_and_le_sqrt_energies hK hg hac hcd hdT hTb
    p A Q hAc hQc
  have heq (r : ℝ) : (∫ x, |A r x*Q r x| ∂ν r) = ∫ x, A r x*Q r x ∂ν r := by
    apply integral_congr_ae
    filter_upwards with x
    exact abs_of_nonneg (mul_nonneg (abs_nonneg _) (normGradSqFun_nonneg _ _ _))
  have hpb : (∫ r in c..d, ∫ x, A r x*Q r x ∂ν r) ≤
      Real.sqrt (∫ r in c..d, ∫ x, A r x^2 ∂ν r)*
        Real.sqrt (∫ r in c..d, ∫ x, Q r x^2 ∂ν r) := by
    calc
      _ = ∫ r in c..d, ∫ x, |A r x*Q r x| ∂ν r := by
        apply intervalIntegral.integral_congr
        intro r _
        exact (heq r).symm
      _ ≤ _ := hp.2
  have hcont (F : ℝ → M → ℝ)
      (hF : ContinuousOn (Function.uncurry F) (Icc c d ×ˢ univ)) :
      ContinuousOn (fun r => ∫ x, F r x ∂ν r) (Icc c d) :=
    hK.continuousOn_conjugate_moving_integral hg (hac.trans_lt (hcd.trans_lt hdT)) hTb p htime F hF
  have hspace (r : ℝ) (hr : r ∈ Icc c d) {F : ℝ → M → ℝ}
      (hF : ContinuousOn (Function.uncurry F) (Icc c d ×ˢ univ)) : Integrable (F r) (ν r) := by
    let : IsProbabilityMeasure (ν r) := hK.isProbabilityMeasure_conjugate
      (htime hr).1 (htime hr).2 hTb p
    have hs : Continuous (F r) := hF.comp_continuous
      (f := fun x : M => (r,x)) (continuous_const.prodMk continuous_id)
      (fun _ => ⟨hr,mem_univ _⟩)
    exact hs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpoint (r : ℝ) (hr : r ∈ Icc c d) :
      (∫ x, A r x*G r x^2 ∂ν r) ≤ C*(∫ x, A r x*Q r x ∂ν r) := by
    have hb := integral_mono (hspace r hr hAG2c)
      ((hspace r hr hAQc).const_mul C) (fun x => by
        have hgu := closedTangent_heat_test_gradient_sq_le_initial S hS hg hK hac
          (hdT.le.trans hTb) hflow u hu hheat hgrad hr x
        have hcs := (g r).metric_inner_cauchy_schwarz_sq x
          (gradientFun (g r) (f r) x) (gradientFun (g r) (u r) x)
        have ht : G r x^2 ≤ Q r x*C := hcs.trans
          (mul_le_mul_of_nonneg_left hgu (normGradSqFun_nonneg _ _ _))
        change A r x*G r x^2 ≤ C*(A r x*Q r x)
        calc
          _ ≤ A r x*(Q r x*C) := mul_le_mul_of_nonneg_left ht (abs_nonneg _)
          _ = _ := by ring)
    simpa only [integral_const_mul] using hb
  have ht := intervalIntegral.integral_mono_on (μ := volume) hcd
    ((hcont _ hAG2c).intervalIntegrable_of_Icc hcd)
    (((hcont _ hAQc).intervalIntegrable_of_Icc hcd).const_mul C) hpoint
  rw [intervalIntegral.integral_const_mul] at ht
  have henergy := ht.trans (mul_le_mul_of_nonneg_left hpb hC)
  exact ⟨fun r hr => hspace r hr hAGc,hc.1,
    hc.2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt henergy) (Real.sqrt_nonneg _))⟩

end RicciFlow.VolumeDichotomy
