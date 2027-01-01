/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualForwardHessian
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualTest
import RicciFlow.Bamler.Entropy.PointedSolitonDefect
import RicciFlow.Analysis.Heat.Evolving.ProductEnergy

/-! # The actual tensor-defect envelope against the original terminal dual

Its spacetime cost is paid by the same-pole tensor energy and the genuine
forward heat-test initial C1 cap. The exact native gradient-energy law
supplies the Hessian cost; no Hessian budget or entropy premise is added.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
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

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- Tensor Cauchy--Schwarz controls the literal source tensor pairing by
its same-kernel norm envelope, for every signed scalar multiplier. -/
theorem closedTangent_soliton_tensor_pairing_abs_le_envelope
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    {s T : ℝ} (hsT : s < T) (p : M) (u : M → ℝ) (x : M) (z : ℝ) :
    let f := kernelPotential g K s T p
    let Z := metricRicciAt (g s) x+hessTensorAt (g s) f x-
      (1/(2*(T-s))) • metricTensor0S (g s) x
    |2*(T-s)*z*inner0S (g s) x 2 Z (hessTensorAt (g s) u x)| ≤
      2* |z| *(T-s)*Real.sqrt (kernelSolitonDefectSq g K s T p x)*
        Real.sqrt (normSq0S (g s) x 2 (hessTensorAt (g s) u x)) := by
  intro f Z
  have hτ : 0 < T-s := sub_pos.mpr hsT
  have hh := mul_le_mul_of_nonneg_left
    (abs_inner0S_le (g s) x 2 Z (hessTensorAt (g s) u x))
    (show 0 ≤ 2* |z| *(T-s) by positivity)
  calc
    _ = (2* |z| *(T-s))* |inner0S (g s) x 2 Z (hessTensorAt (g s) u x)| := by
      rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos hτ]
      ring
    _ ≤ (2* |z| *(T-s))*(Real.sqrt (normSq0S (g s) x 2 Z)*
      Real.sqrt (normSq0S (g s) x 2 (hessTensorAt (g s) u x))) := hh
    _ = _ := by change _ = 2* |z| *(T-s)*Real.sqrt (normSq0S (g s) x 2 Z)*_ ; ring

/-- The nonnegative envelope of the actual tensor commutator has a derived
bound against the literal same-kernel dual. Both endpoint test bounds are
true data, and all source integrabilities are consequences. -/
theorem closedTangent_doob_dual_tensor_cost_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b c d T A C : ℝ} (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hac : a ≤ c) (hcd : c < d) (hdT : d < T) (hTb : T ≤ b)
    (hflow : Ioo c d ⊆ J.regular) (hcarrier : Icc c d ⊆ J.carrier)
    (p : M) {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hamp : ∀ x, |ψ x| ≤ A)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc c d ×ˢ univ))
    (hheat : ∀ r ∈ Ioo c d, ∀ x,
      HasDerivAt (fun q => u q x) (sliceLaplacian S.base.metric r (u r) x) r)
    (hgrad : ∀ x, normGradSqFun (S.base.metric c) (u c) x ≤ C) :
    let g := S.base.metric
    let ν (r : ℝ) := conjugateKernelMeasure g K T p r
    let v := closedTangentDoobDualTest g K T p d ψ
    let B (r : ℝ) (x : M) := kernelSolitonDefectSq g K r T p x
    let H (r : ℝ) (x : M) := normSq0S (g r) x 2 (hessTensorAt (g r) (u r) x)
    let Q (r : ℝ) (x : M) := 2* |v r x| *(T-r)*Real.sqrt (B r x)*Real.sqrt (H r x)
    (∀ r ∈ Icc c d, Integrable (Q r) (ν r)) ∧
      IntegrableOn (fun r => ∫ x, Q r x ∂ν r) (Icc c d) ∧
      IntervalIntegrable (fun r => ∫ x, B r x ∂ν r) volume c d ∧
      (∫ r in c..d, ∫ x, Q r x ∂ν r) ≤
        2*A*(T-c)*Real.sqrt (∫ r in c..d, ∫ x, B r x ∂ν r)*Real.sqrt (C/2) := by
  intro g ν v B H Q
  have htime : Icc c d ⊆ Icc a T := fun r hr => ⟨hac.trans hr.1,hr.2.trans hdT.le⟩
  have hm := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hv := (closedTangent_doob_dual_joint_smooth hK hg hac hcd hdT hTb p hψ).continuousOn
  have hB : ContinuousOn (Function.uncurry B) (Icc c d ×ˢ univ) :=
    kernelSolitonDefectSq_continuousOn S hS hK hg hac hcd hdT hTb hcarrier p
  have hH : ContinuousOn (Function.uncurry H) (Icc c d ×ˢ univ) :=
    hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc hcd) hm
      (hS.smoothMetric.metricTensor_cont.mono hcarrier) u hu
  let P (r : ℝ) (x : M) := Real.sqrt (B r x)*Real.sqrt (H r x)
  have hP : ContinuousOn (Function.uncurry P) (Icc c d ×ˢ univ) := by
    intro z hz
    exact ((hB z hz).sqrt).mul ((hH z hz).sqrt)
  have hQ : ContinuousOn (Function.uncurry Q) (Icc c d ×ˢ univ) := by
    intro z hz
    exact (((((hv z hz).abs.const_mul 2).mul
      (continuousWithinAt_const.sub continuousWithinAt_fst)).mul ((hB z hz).sqrt)).mul
        ((hH z hz).sqrt))
  have hmoving (F : ℝ → M → ℝ)
      (hF : ContinuousOn (Function.uncurry F) (Icc c d ×ˢ univ)) :
      ContinuousOn (fun r => ∫ x, F r x ∂ν r) (Icc c d) :=
    hK.continuousOn_conjugate_moving_integral hg (hac.trans_lt (hcd.trans hdT)) hTb p htime F hF
  have hspace (r : ℝ) (hr : r ∈ Icc c d) (F : ℝ → M → ℝ)
      (hF : ContinuousOn (Function.uncurry F) (Icc c d ×ˢ univ)) : Integrable (F r) (ν r) := by
    let : IsProbabilityMeasure (ν r) :=
      hK.isProbabilityMeasure_conjugate (htime hr).1 (htime hr).2 hTb p
    have hs : Continuous (F r) := hF.comp_continuous
      (f := fun x : M => (r,x)) (continuous_const.prodMk continuous_id)
      (fun _ => ⟨hr,mem_univ _⟩)
    exact hs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hA : 0 ≤ A := (abs_nonneg (ψ p)).trans (hamp p)
  have hτ : 0 ≤ T-c := sub_nonneg.mpr (hcd.le.trans hdT.le)
  have hfactor : 0 ≤ 2*A*(T-c) := by positivity
  have hpoint (r : ℝ) (hr : r ∈ Icc c d) :
      (∫ x, Q r x ∂ν r) ≤ (2*A*(T-c))*(∫ x, P r x ∂ν r) := by
    have hh := integral_mono (hspace r hr Q hQ) ((hspace r hr P hP).const_mul (2*A*(T-c)))
      (fun x => by
        have hb := closedTangent_doob_dual_abs_le hK (hac.trans hr.1) hr.2 hdT hTb p
          hψ.continuous hamp x
        have ht : 0 ≤ T-r := sub_nonneg.mpr (hr.2.trans hdT.le)
        have hc := mul_le_mul hb (sub_le_sub_left hr.1 T) ht hA
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc
          (by norm_num : (0:ℝ) ≤ 2))
          (mul_nonneg (Real.sqrt_nonneg (B r x)) (Real.sqrt_nonneg (H r x)))
        change Q r x ≤ (2*A*(T-c))*P r x
        dsimp only [Q,P]
        nlinarith only [hmul])
    simpa only [integral_const_mul] using hh
  have hQi : IntervalIntegrable (fun r => ∫ x, Q r x ∂ν r) volume c d :=
    (hmoving Q hQ).intervalIntegrable_of_Icc hcd.le
  have hPi : IntervalIntegrable (fun r => ∫ x, P r x ∂ν r) volume c d :=
    (hmoving P hP).intervalIntegrable_of_Icc hcd.le
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hcd.le hQi
    (hPi.const_mul (2*A*(T-c))) hpoint
  rw [intervalIntegral.integral_const_mul] at hmono
  have hcauchy := (abs_product_time_integrable_and_le_sqrt_energies hK hg hac hcd.le hdT
    hTb p (fun r x => Real.sqrt (B r x)) (fun r x => Real.sqrt (H r x)) hB.sqrt hH.sqrt).2
  have hprod (r : ℝ) (x : M) : |Real.sqrt (B r x)*Real.sqrt (H r x)| = P r x :=
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg (B r x)) (Real.sqrt_nonneg (H r x)))
  have hsqB (r : ℝ) (x : M) : Real.sqrt (B r x)^2 = B r x :=
    Real.sq_sqrt (kernelSolitonDefectSq_nonneg _ _ _ _ _ _)
  have hsqH (r : ℝ) (x : M) : Real.sqrt (H r x)^2 = H r x :=
    Real.sq_sqrt (normSq0S_nonneg _ _ _ _)
  simp only [hprod,hsqB,hsqH] at hcauchy
  have hessian := closedTangent_heat_test_unweighted_hessian_energy S hS hg hK hac hcd hdT
    hTb hflow hcarrier p u hu hheat hgrad
  have hHbound : (∫ r in c..d, ∫ x, H r x ∂ν r) ≤ C/2 := by
    linarith only [hessian.2.2]
  have hfinal := hcauchy.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hHbound)
    (Real.sqrt_nonneg _))
  refine ⟨fun r hr => hspace r hr Q hQ,(hmoving Q hQ).integrableOn_Icc,
    (hmoving B hB).intervalIntegrable_of_Icc hcd.le,?_⟩
  have hh := hmono.trans (mul_le_mul_of_nonneg_left hfinal hfactor)
  simpa only [mul_assoc] using hh

end RicciFlow.VolumeDichotomy
