/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedWeightedExpectationLocal
import RicciFlow.Geometry.Flow.RicciFlow.ConjugateHeatGradientPowers

/-! # Original-band exponentially weighted diagonal Hessian energy

The local weighted adjoint identity and diagonal heat-gradient dissipation
control every natural Hessian weight, including the plain Hessian mass.
The actual scalar lower bound is needed only at interior times. Both endpoint
traces and time integrability follow from original closed-band regularity.
This is the diagonal energy ingredient for `eq_int_nab2nab_p` and
`eq_nab2yypealphC` in Bamler III, arXiv:2009.03243v2,
`Prop_properties_splitting_map`, using the adjoint route behind
`eq_int_tauR_computation`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Parabolic RicciFlow.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Integrability and diagonal Hessian dissipation with an actual exponential kernel weight. -/
theorem conjugate_heat_gradient_power_exp_energy_integrable_and_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
  {a b s d T : ℝ} {K : KernelFunction M}
  (hK : IsEvolvingHeatKernel S.base.metric a b K)
  (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
  (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
  (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc s d ⊆ J.carrier)
  (p : M) (u : ℝ → M → ℝ)
  (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
  (hheat_u : ∀ t ∈ Ioo s d, ∀ x, HasDerivAt (fun r => u r x)
    (sliceLaplacian S.base.metric t (u t) x) t)
  (n : ℕ) (α B : ℝ) (hα : α ∈ Icc (0 : ℝ) 1)
  (hR : ∀ t ∈ Ioo s d, ∀ x, -B ≤ metricScalarAt (S.base.metric t) x) :
    let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T p t
  let Q := fun t => normGradSqFun (g t) (u t)
  let H := fun t x => normSq0S (g t) x 2 (hessTensorAt (g t) (u t) x)
  let w := fun t x => Real.exp (α * kernelPotential g K t T p x)
  let F := fun t => ∫ x, Q t x ^ (n + 1) * w t x ∂ν t
  let G := fun t => ∫ x, H t x * Q t x ^ n * w t x ∂ν t
  IntervalIntegrable G volume s d ∧
    2 * (n + 1 : ℝ) * (∫ t in s..d, G t) ≤ F s - F d +
      α * ((Module.finrank ℝ E : ℝ) / (2 * (T - d)) + B) * (∫ t in s..d, F t) := by
  rcases hsd.eq_or_lt with rfl | hsd'
  · exact ⟨IntervalIntegrable.refl, by
      simp only [intervalIntegral.integral_same, mul_zero, sub_self, add_zero, le_refl]⟩
  let g := S.base.metric
  let ν := fun q => conjugateKernelMeasure g K T p q
  let Q := fun q => normGradSqFun (g q) (u q)
  let Hess := fun q x => normSq0S (g q) x 2 (hessTensorAt (g q) (u q) x)
  let f := fun q => kernelPotential g K q T p
  let w := fun q x => Real.exp (α * f q x)
  let W := fun q x => Q q x ^ (n + 1)
  let HW := fun q x => Hess q x * Q q x ^ n * w q x
  let F := fun q => ∫ x, W q x * w q x ∂ν q
  let G := fun q => ∫ x, HW q x ∂ν q
  let C := 2 * (n + 1 : ℝ)
  let L := α * ((Module.finrank ℝ E : ℝ) / (2 * (T - d)) + B)
  let R := fun q x => derivWithin (fun r => W r x) (Icc s d) q -
    sliceLaplacian g q (W q) x
  let V := fun q => normGradSqFun (g q) (f q)
  let D := fun q => ∫ x, (R q x +
    α * W q x * ((Module.finrank ℝ E : ℝ) / (2 * (T - q)) - metricScalarAt (g q) x) +
    (α ^ 2 - α) * W q x * V q x) * w q x ∂ν q
  have htime : Icc s d ⊆ Icc a T := fun q hq => ⟨has.trans hq.1, hq.2.trans hdT.le⟩
  have hband : Ioo s d ⊆ Ioo a T := fun q hq => ⟨has.trans_lt hq.1, hq.2.trans hdT⟩
  have haT : a < T := has.trans_lt (hsd.trans_lt hdT)
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hQ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry Q)
      (Icc s d ×ˢ univ) :=
    contMDiffOn_gradient_energy_of_joint_metric_within_normed g hmetric hu
  have hW : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry W)
      (Icc s d ×ˢ univ) := hQ.pow _
  have hf := (kernelPotential_contMDiffOn_earlier hK hTb p).mono
    (prod_mono (show Icc s d ⊆ Ico a T from
      fun q hq => ⟨has.trans hq.1, hq.2.trans_lt hdT⟩) Subset.rfl)
  have hw : ContinuousOn (Function.uncurry w) (Icc s d ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hf.continuousOn)
  have hHc := hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc hsd')
    hmetric (hS.smoothMetric.metricTensor_cont.mono hcarrier) u hu
  have hHWc : ContinuousOn (Function.uncurry HW) (Icc s d ×ˢ univ) :=
    (hHc.mul (hQ.continuousOn.pow _)).mul hw
  have hRc : ContinuousOn (Function.uncurry R) (Icc s d ×ˢ univ) :=
    (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc hsd') hmetric hW).continuousOn
  have hFc : ContinuousOn F (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime
      (fun q x => W q x * w q x) (hW.continuousOn.mul hw)
  have hGc : ContinuousOn G (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime HW hHWc
  have hi (q : ℝ) (hq : q ∈ Icc s d) {z : M → ℝ} (hz : Continuous z) :
      Integrable z (ν q) := by
    let : IsProbabilityMeasure (ν q) :=
      hK.isProbabilityMeasure_conjugate (htime hq).1 (htime hq).2 hTb p
    exact hz.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hui := hu.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hFd (q : ℝ) (hq : q ∈ Ioo s d) : HasDerivAt F (D q) q := by
    have hh := integral_exp_kernelPotential_test_hasDerivAt_on S hS hflow hg hK
      has hdT.le hq hTb p α (ψ := W) (hW.mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
    apply hh.congr_deriv
    simp only [D, R, V, w, f, ν, g, derivWithin_of_mem_nhds (Icc_mem_nhds hq.1 hq.2)]
  have hbase (q : ℝ) (hq : q ∈ Ioo s d) (x : M) :
      R q x ≤ -C * (Hess q x * Q q x ^ n) := by
    dsimp only [R]
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hq.1 hq.2)]
    cases n with
    | zero =>
      have hh := heat_gradient_pairing_evolution S hS hg has (hdT.le.trans hTb)
        (hband.trans hflow) u u hui hui hq (hheat_u q hq) (hheat_u q hq) x
      change deriv (fun r => Q r x) q - sliceLaplacian g q (Q q) x = -2 * Hess q x at hh
      simpa only [W, C, Nat.cast_zero, zero_add, pow_one, pow_zero, mul_one] using hh.le
    | succ m =>
      calc
        _ ≤ -2 * (m + 2 : ℝ) * Q q x ^ (m + 1) * Hess q x :=
          heat_gradient_power_le S hS hg has (hdT.le.trans hTb) (hband.trans hflow)
            u hui hq (hheat_u q hq) m x
        _ = _ := by
          dsimp only [C]
          push_cast
          ring
  have hbound (q : ℝ) (hq : q ∈ Ioo s d) : D q ≤ -C * G q + L * F q := by
    have hqc : q ∈ Icc s d := Ioo_subset_Icc_self hq
    have hRs : Continuous (R q) := continuousOn_univ.mp (hRc.uncurry_left q hqc)
    have hWs : Continuous (W q) := continuousOn_univ.mp (hW.continuousOn.uncurry_left q hqc)
    have hws : Continuous (w q) := continuousOn_univ.mp (hw.uncurry_left q hqc)
    have hVs : Continuous (V q) :=
      (normGradSqFun_contMDiff (g q)
        (kernelPotential_contMDiff hK (htime hqc).1 (hband hq).2 hTb p)).continuous
    have hSc : Continuous (fun x => metricScalarAt (g q) x) :=
      (metricScalar_smooth (g q)).continuous
    have hDi : Integrable (fun x => (R q x + α * W q x *
        ((Module.finrank ℝ E : ℝ) / (2 * (T - q)) - metricScalarAt (g q) x) +
        (α ^ 2 - α) * W q x * V q x) * w q x) (ν q) := hi q hqc
      (((hRs.add ((continuous_const.mul hWs).mul (continuous_const.sub hSc))).add
        ((continuous_const.mul hWs).mul hVs)).mul hws)
    have hGi := hi q hqc (continuousOn_univ.mp (hHWc.uncurry_left q hqc))
    have hFi : Integrable (fun x => W q x * w q x) (ν q) := hi q hqc (hWs.mul hws)
    calc
      D q ≤ ∫ x, -C * HW q x + L * (W q x * w q x) ∂ν q := by
        apply integral_mono hDi ((hGi.const_mul (-C)).add (hFi.const_mul L))
        intro x
        simp only [Pi.add_apply]
        have hQ0 : 0 ≤ Q q x := normGradSqFun_nonneg (g q) (u q) x
        have hW0 : 0 ≤ W q x := pow_nonneg hQ0 _
        have hV0 : 0 ≤ V q x := normGradSqFun_nonneg (g q) (f q) x
        have hαterm : (α ^ 2 - α) * W q x * V q x ≤ 0 := by
          have ha : α ^ 2 - α ≤ 0 := by nlinarith only [hα.1, hα.2]
          exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ha hW0) hV0
        have hfrac : (Module.finrank ℝ E : ℝ) / (2 * (T - q)) ≤
            (Module.finrank ℝ E : ℝ) / (2 * (T - d)) := by
          apply div_le_div_of_nonneg_left (Nat.cast_nonneg _)
          · linarith only [hdT]
          · linarith only [hq.2]
        have hscalar : (Module.finrank ℝ E : ℝ) / (2 * (T - q)) - metricScalarAt (g q) x ≤
            (Module.finrank ℝ E : ℝ) / (2 * (T - d)) + B := by
          linarith only [hfrac, hR q hq x]
        have hsource := mul_le_mul_of_nonneg_left hscalar (mul_nonneg hα.1 hW0)
        have hb := hbase q hq x
        have hh : R q x + α * W q x *
            ((Module.finrank ℝ E : ℝ) / (2 * (T - q)) - metricScalarAt (g q) x) +
            (α ^ 2 - α) * W q x * V q x ≤ -C * (Hess q x * Q q x ^ n) + L * W q x := by
          dsimp only [L]
          nlinarith only [hb, hsource, hαterm]
        have hh' := mul_le_mul_of_nonneg_right hh (Real.exp_pos (α * f q x)).le
        dsimp only [HW, w] at hh' ⊢
        nlinarith only [hh']
      _ = -C * G q + L * F q := by
        rw [integral_add (hGi.const_mul (-C)) (hFi.const_mul L), integral_const_mul,
          integral_const_mul]
  have hupper : ContinuousOn (fun q => -C * G q + L * F q) (Icc s d) :=
    (continuousOn_const.mul hGc).add (continuousOn_const.mul hFc)
  have hFTC := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hsd hFc
    (fun q hq => (hFd q hq).hasDerivWithinAt) hupper.integrableOn_Icc hbound
  rw [intervalIntegral.integral_add ((hGc.intervalIntegrable_of_Icc hsd).const_mul (-C))
    ((hFc.intervalIntegrable_of_Icc hsd).const_mul L), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hFTC
  change IntervalIntegrable G volume s d ∧
    C * (∫ q in s..d, G q) ≤ F s - F d + L * (∫ q in s..d, F q)
  exact ⟨hGc.intervalIntegrable_of_Icc hsd, by linarith only [hFTC]⟩

end RicciFlow.Bamler.Entropy
