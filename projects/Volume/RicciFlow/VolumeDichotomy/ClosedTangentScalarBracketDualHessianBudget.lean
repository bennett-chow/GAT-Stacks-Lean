/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualEnergy
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketPerelmanHessianEnergy
import RicciFlow.Analysis.Heat.Evolving.ProductEnergy
import RicciFlow.Bamler.Entropy.PointedSolitonDefect

/-! # Paying for the true adjoint dual Hessian energy at its terminal face

The actual backward-drift Bochner formula is integrated as a differential
inequality. Its tensor error is retained and estimated by the original
same-pole defect square. No dual derivative budget is assumed.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open _root_.RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The true dual Hessian cost is paid by the terminal C1 cap and the
actual source tensor error times its own fourth-gradient moment. All three
spacetime moments are finite by the original compact geometry. -/
theorem closedTangent_doob_dual_hessian_energy_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b c d T C : ℝ} (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hac : a ≤ c) (hcd : c < d) (hdT : d < T) (hTb : T ≤ b)
    (hcarrier : Icc c d ⊆ J.carrier) (hflow : Ioo c d ⊆ J.regular)
    (p : M) {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (hterminal : ∀ x, normGradSqFun (S.base.metric d) ψ x ≤ C) :
    let g := S.base.metric
    let ν (r : ℝ) := conjugateKernelMeasure g K T p r
    let v := closedTangentDoobDualTest g K T p d ψ
    let X (r : ℝ) := ∫ x, normSq0S (g r) x 2 (hessTensorAt (g r) (v r) x) ∂ν r
    let Y (r : ℝ) := ∫ x, (normGradSqFun (g r) (v r) x)^2 ∂ν r
    let D (r : ℝ) := ∫ x, kernelSolitonDefectSq g K r T p x ∂ν r
    IntervalIntegrable X volume c d ∧ IntervalIntegrable Y volume c d ∧
      IntervalIntegrable D volume c d ∧
      2*(∫ r in c..d, X r) ≤ C+
        4*Real.sqrt (∫ r in c..d, D r)*Real.sqrt (∫ r in c..d, Y r) := by
  intro g ν v X Y D
  let q (r : ℝ) := normGradSqFun (g r) (v r)
  let B (r : ℝ) (x : M) := kernelSolitonDefectSq g K r T p x
  let A (r : ℝ) (x : M) := Real.sqrt (B r x)
  let P (r : ℝ) := ∫ x, A r x*q r x ∂ν r
  let E (r : ℝ) := ∫ x, q r x ∂ν r
  have htime : Icc c d ⊆ Icc a T := fun r hr => ⟨hac.trans hr.1,hr.2.trans hdT.le⟩
  have hm := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hv := closedTangent_doob_dual_joint_smooth hK hg hac hcd hdT hTb p hψ
  have hqc : ContinuousOn (Function.uncurry q) (Icc c d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g hm hv).continuousOn
  have hBc : ContinuousOn (Function.uncurry B) (Icc c d ×ˢ univ) :=
    kernelSolitonDefectSq_continuousOn S hS hK hg hac hcd hdT hTb hcarrier p
  have hAc : ContinuousOn (Function.uncurry A) (Icc c d ×ˢ univ) := hBc.sqrt
  have hmoving (F : ℝ → M → ℝ)
      (hF : ContinuousOn (Function.uncurry F) (Icc c d ×ˢ univ)) :
      ContinuousOn (fun r => ∫ x, F r x ∂ν r) (Icc c d) :=
    hK.continuousOn_conjugate_moving_integral hg (hac.trans_lt (hcd.trans hdT)) hTb p htime F hF
  have hXc : ContinuousOn X (Icc c d) := by
    simpa only [one_mul] using
      (closedTangent_bracket_hessian_moment_regular S hS hg hK hac hcd hdT hTb
        hcarrier p v hv (fun _ => 1) continuous_const).2
  have hq₂c : ContinuousOn (Function.uncurry (fun r x => q r x^2)) (Icc c d ×ˢ univ) := by
    intro z hz
    exact (hqc z hz).pow 2
  have hAPc : ContinuousOn (Function.uncurry (fun r x => A r x*q r x))
      (Icc c d ×ˢ univ) := by
    intro z hz
    exact (hAc z hz).mul (hqc z hz)
  have hYi : IntervalIntegrable Y volume c d :=
    (hmoving (fun r x => q r x^2) hq₂c).intervalIntegrable_of_Icc hcd.le
  have hDi : IntervalIntegrable D volume c d := (hmoving B hBc).intervalIntegrable_of_Icc hcd.le
  have hXi : IntervalIntegrable X volume c d := hXc.intervalIntegrable_of_Icc hcd.le
  have hPc : ContinuousOn P (Icc c d) := hmoving (fun r x => A r x*q r x) hAPc
  have hPi : IntervalIntegrable P volume c d := hPc.intervalIntegrable_of_Icc hcd.le
  have hEc : ContinuousOn E (Icc c d) := hmoving q hqc
  have hcauchy : (∫ r in c..d, P r) ≤
      Real.sqrt (∫ r in c..d, D r)*Real.sqrt (∫ r in c..d, Y r) := by
    have hh := (abs_product_time_integrable_and_le_sqrt_energies hK hg hac hcd.le hdT hTb
      p A q hAc hqc).2
    have hprod (r : ℝ) (x : M) : |A r x*q r x| = A r x*q r x :=
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (normGradSqFun_nonneg _ _ _))
    have hsq (r : ℝ) (x : M) : A r x^2 = B r x :=
      Real.sq_sqrt (kernelSolitonDefectSq_nonneg _ _ _ _ _ _)
    simpa only [hprod,hsq] using hh
  have hspace (r : ℝ) (hr : r ∈ Icc c d) {F : M → ℝ} (hF : Continuous F) :
      Integrable F (ν r) := by
    let : IsProbabilityMeasure (ν r) :=
      hK.isProbabilityMeasure_conjugate (htime hr).1 (htime hr).2 hTb p
    exact hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hd (r : ℝ) (hr : r ∈ Ioo c d) :
      HasDerivAt E (deriv E r) r ∧ 2*X r-4*P r ≤ deriv E r := by
    have hvr : ContMDiff I 𝓘(ℝ) ∞ (v r) := hv.comp_contMDiff
      (f := fun x : M => (r,x)) (contMDiff_const.prodMk contMDiff_id)
      (fun _ => ⟨⟨hr.1.le,hr.2.le⟩,mem_univ _⟩)
    have hHr : Integrable (fun x => normSq0S (g r) x 2 (hessTensorAt (g r) (v r) x))
        (ν r) := hspace r ⟨hr.1.le,hr.2.le⟩ (normSq_hessTensorAt_contMDiff (g r) hvr).continuous
    have hJr : Integrable (fun x => A r x*q r x) (ν r) :=
      hspace r ⟨hr.1.le,hr.2.le⟩ (hAPc.comp_continuous
        (f := fun x : M => (r,x)) (continuous_const.prodMk continuous_id)
        (fun _ => ⟨⟨hr.1.le,hr.2.le⟩,mem_univ _⟩))
    have hder := closedTangent_doob_dual_gradient_energy_hasDerivAt S hS hg hK hac hr hdT
      hTb (hflow hr) p hψ
    refine ⟨hder.2.congr_deriv hder.2.deriv.symm,?_⟩
    have hb := integral_mono ((hHr.const_mul 2).sub (hJr.const_mul 4)) hder.1 (fun x => by
      let V := gradientFun (g r) (v r) x
      let f := kernelPotential g K r T p
      let Z := metricRicciAt (g r) x+hessTensorAt (g r) f x-
        (1/(2*(T-r))) • metricTensor0S (g r) x
      obtain ⟨basis,hbasis⟩ := exists_orthonormal_basis (g r) x
      have he := abs_apply_le_sqrt_normSq0S (g r) x 2 basis hbasis Z (vec2 V V)
      simp only [Fin.prod_univ_two,vec2,ite_self] at he
      have hq : Real.sqrt ((g r).inner x V V)*Real.sqrt ((g r).inner x V V) = q r x :=
        Real.mul_self_sqrt (normGradSqFun_nonneg (g r) (v r) x)
      rw [hq] at he
      have lower := (neg_le_abs (Z (vec2 V V))).trans he
      have hτpos : 0 < T-r := sub_pos.mpr (hr.2.trans hdT)
      have hτ : 0 ≤ 1/(2*(T-r))*q r x :=
        mul_nonneg (by positivity) (normGradSqFun_nonneg _ _ _)
      dsimp only [Z] at lower
      simp only [sub_apply,add_apply,smul_apply,smul_eq_mul,
        hessTensorAt_apply,metricTensor0S_apply] at lower
      change 2*normSq0S (g r) x 2 (hessTensorAt (g r) (v r) x)-4*(A r x*q r x) ≤
        2*normSq0S (g r) x 2 (hessTensorAt (g r) (v r) x)+
          4*metricRicciAt (g r) x (vec2 V V)+4*hessFun (g r) f x V V
      change -(metricRicciAt (g r) x (vec2 V V)+hessFun (g r) f x V V-
        1/(2*(T-r))*q r x) ≤ A r x*q r x at lower
      linarith only [lower,hτ])
    have hsplit := integral_sub (hHr.const_mul 2) (hJr.const_mul 4)
    simp only [Pi.sub_apply] at hb hsplit
    rw [hsplit,integral_const_mul,integral_const_mul] at hb
    exact hb.trans_eq hder.2.deriv.symm
  have hLoc : ContinuousOn (fun r => 2*X r-4*P r) (Icc c d) := by
    intro r hr
    exact ((hXc r hr).const_mul 2).sub ((hPc r hr).const_mul 4)
  have hiOn := hLoc.integrableOn_Icc (μ := volume)
  have hineq := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hcd.le hEc
    (fun r hr => (hd r hr).1.hasDerivWithinAt) hiOn (fun r hr => (hd r hr).2)
  have htimeSplit := intervalIntegral.integral_sub (hXi.const_mul 2) (hPi.const_mul 4)
  rw [htimeSplit,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hineq
  have hEd : E d ≤ C := by
    let : IsProbabilityMeasure (ν d) :=
      hK.isProbabilityMeasure_conjugate (hac.trans hcd.le) hdT.le hTb p
    have hvd : v d = ψ := funext fun x =>
      closedTangent_doob_dual_terminal hK (hac.trans hcd.le) hdT hTb p ψ x
    change (∫ x, normGradSqFun (g d) (v d) x ∂ν d) ≤ C
    rw [hvd]
    have hi := (normGradSqFun_contMDiff (g d) hψ).continuous.integrable_of_hasCompactSupport
      (μ := ν d) (HasCompactSupport.of_compactSpace _)
    have hb := integral_mono hi (integrable_const C) hterminal
    simpa using hb
  have hEc₀ : 0 ≤ E c := integral_nonneg (fun x => normGradSqFun_nonneg _ _ _)
  exact ⟨hXi,hYi,hDi,by nlinarith only [hineq,hEd,hEc₀,hcauchy]⟩

end RicciFlow.VolumeDichotomy
