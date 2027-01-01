/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedWeightedExpectationLocal
import RicciFlow.Geometry.Flow.RicciFlow.ConjugateHeatMixedGradientPowers

/-! # Original-band exponentially weighted mixed Hessian energy

The local weighted adjoint identity and the mixed gradient-power residual
retain both actual Hessian dissipations and both diagonal source energies.
All densities are integrable by original closed-band regularity. This is
the mixed energy ingredient for `eq_int_nab2nab_p` and `eq_nab2yypealphC`
in Bamler III, arXiv:2009.03243v2, `Prop_properties_splitting_map`,
using the adjoint route behind `eq_int_tauR_computation`.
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

/-- Both weighted mixed Hessian integrabilities and their actual endpoint/source bound. -/
theorem conjugate_heat_mixed_gradient_power_exp_energy_integrable_and_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc s d ⊆ J.carrier)
    (p : M) (u v : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (Icc s d ×ˢ univ))
    (hheat_u : ∀ t ∈ Ioo s d, ∀ x, HasDerivAt (fun r => u r x)
      (sliceLaplacian S.base.metric t (u t) x) t)
    (hheat_v : ∀ t ∈ Ioo s d, ∀ x, HasDerivAt (fun r => v r x)
      (sliceLaplacian S.base.metric t (v t) x) t)
    (n : ℕ) (α B : ℝ) (hα : α ∈ Icc (0 : ℝ) 1)
    (hR : ∀ t ∈ Ioo s d, ∀ x, -B ≤ metricScalarAt (S.base.metric t) x) :
    let g := S.base.metric
    let ν := fun t => conjugateKernelMeasure g K T p t
    let Q := fun t => normGradSqFun (g t) (u t)
    let P := fun t => normGradSqFun (g t) (v t)
    let Hu := fun t x => normSq0S (g t) x 2 (hessTensorAt (g t) (u t) x)
    let Hv := fun t x => normSq0S (g t) x 2 (hessTensorAt (g t) (v t) x)
    let w := fun t x => Real.exp (α * kernelPotential g K t T p x)
    let F := fun t => ∫ x, Q t x * P t x ^ (n + 2) * w t x ∂ν t
    let G1 := fun t => ∫ x, Hu t x * P t x ^ (n + 2) * w t x ∂ν t
    let G2 := fun t => ∫ x, Q t x * P t x ^ (n + 1) * Hv t x * w t x ∂ν t
    let D1 := fun t => ∫ x, Hu t x * Q t x * w t x ∂ν t
    let D2 := fun t => ∫ x, Hv t x * P t x ^ (2 * n + 3) * w t x ∂ν t
    IntervalIntegrable G1 volume s d ∧ IntervalIntegrable G2 volume s d ∧
      2 * (∫ t in s..d, G1 t) + 2 * (n + 2 : ℝ) * (∫ t in s..d, G2 t) ≤
        F s - F d + 4 * (n + 2 : ℝ) * ((∫ t in s..d, D1 t) + (∫ t in s..d, D2 t)) +
          α * ((Module.finrank ℝ E : ℝ) / (2 * (T - d)) + B) * (∫ t in s..d, F t) := by
  rcases hsd.eq_or_lt with rfl | hsd'
  · exact ⟨IntervalIntegrable.refl, IntervalIntegrable.refl, by
      simp only [intervalIntegral.integral_same, mul_zero, sub_self, add_zero, le_refl]⟩
  let g := S.base.metric
  let ν := fun q => conjugateKernelMeasure g K T p q
  let Q := fun q => normGradSqFun (g q) (u q)
  let P := fun q => normGradSqFun (g q) (v q)
  let Hu := fun q x => normSq0S (g q) x 2 (hessTensorAt (g q) (u q) x)
  let Hv := fun q x => normSq0S (g q) x 2 (hessTensorAt (g q) (v q) x)
  let f := fun q => kernelPotential g K q T p
  let w := fun q x => Real.exp (α * f q x)
  let W := fun q x => Q q x * P q x ^ (n + 2)
  let A1 := fun q x => Hu q x * P q x ^ (n + 2) * w q x
  let A2 := fun q x => Q q x * P q x ^ (n + 1) * Hv q x * w q x
  let A3 := fun q x => Hu q x * Q q x * w q x
  let A4 := fun q x => Hv q x * P q x ^ (2 * n + 3) * w q x
  let F := fun q => ∫ x, W q x * w q x ∂ν q
  let G1 := fun q => ∫ x, A1 q x ∂ν q
  let G2 := fun q => ∫ x, A2 q x ∂ν q
  let D1 := fun q => ∫ x, A3 q x ∂ν q
  let D2 := fun q => ∫ x, A4 q x ∂ν q
  let k := 2 * (n + 2 : ℝ)
  let l := 4 * (n + 2 : ℝ)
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
  have hP : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry P)
      (Icc s d ×ˢ univ) :=
    contMDiffOn_gradient_energy_of_joint_metric_within_normed g hmetric hv
  have hW : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry W)
      (Icc s d ×ˢ univ) := hQ.mul (hP.pow _)
  have hf := (kernelPotential_contMDiffOn_earlier hK hTb p).mono
    (prod_mono (show Icc s d ⊆ Ico a T from
      fun q hq => ⟨has.trans hq.1, hq.2.trans_lt hdT⟩) Subset.rfl)
  have hw : ContinuousOn (Function.uncurry w) (Icc s d ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hf.continuousOn)
  have hHu := hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc hsd')
    hmetric (hS.smoothMetric.metricTensor_cont.mono hcarrier) u hu
  have hHv := hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc hsd')
    hmetric (hS.smoothMetric.metricTensor_cont.mono hcarrier) v hv
  have hA1 : ContinuousOn (Function.uncurry A1) (Icc s d ×ˢ univ) :=
    (hHu.mul (hP.continuousOn.pow _)).mul hw
  have hA2 : ContinuousOn (Function.uncurry A2) (Icc s d ×ˢ univ) :=
    ((hQ.continuousOn.mul (hP.continuousOn.pow _)).mul hHv).mul hw
  have hA3 : ContinuousOn (Function.uncurry A3) (Icc s d ×ˢ univ) :=
    (hHu.mul hQ.continuousOn).mul hw
  have hA4 : ContinuousOn (Function.uncurry A4) (Icc s d ×ˢ univ) :=
    (hHv.mul (hP.continuousOn.pow _)).mul hw
  have hRc : ContinuousOn (Function.uncurry R) (Icc s d ×ˢ univ) :=
    (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc hsd') hmetric hW).continuousOn
  have hFc : ContinuousOn F (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime
      (fun q x => W q x * w q x) (hW.continuousOn.mul hw)
  have hG1c : ContinuousOn G1 (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime A1 hA1
  have hG2c : ContinuousOn G2 (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime A2 hA2
  have hD1c : ContinuousOn D1 (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime A3 hA3
  have hD2c : ContinuousOn D2 (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime A4 hA4
  have hi (q : ℝ) (hq : q ∈ Icc s d) {z : M → ℝ} (hz : Continuous z) :
      Integrable z (ν q) := by
    let : IsProbabilityMeasure (ν q) :=
      hK.isProbabilityMeasure_conjugate (htime hq).1 (htime hq).2 hTb p
    exact hz.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hui := hu.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hvi := hv.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hFd (q : ℝ) (hq : q ∈ Ioo s d) : HasDerivAt F (D q) q := by
    have hh := integral_exp_kernelPotential_test_hasDerivAt_on S hS hflow hg hK
      has hdT.le hq hTb p α (ψ := W) (hW.mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
    apply hh.congr_deriv
    simp only [D, R, V, w, f, ν, g, derivWithin_of_mem_nhds (Icc_mem_nhds hq.1 hq.2)]
  have hbase (q : ℝ) (hq : q ∈ Ioo s d) (x : M) :
      R q x ≤ -2 * Hu q x * P q x ^ (n + 2) -
        k * Q q x * P q x ^ (n + 1) * Hv q x +
        l * (Hu q x * Q q x + Hv q x * P q x ^ (2 * n + 3)) := by
    dsimp only [R]
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hq.1 hq.2)]
    simpa only [W, Q, P, Hu, Hv, k, l, g] using
      (heat_mixed_gradient_power_le S hS hg has (hdT.le.trans hTb) (hband.trans hflow)
        u v hui hvi hq (hheat_u q hq) (hheat_v q hq) n x)
  have hbound (q : ℝ) (hq : q ∈ Ioo s d) :
      D q ≤ -2 * G1 q - k * G2 q + l * (D1 q + D2 q) + L * F q := by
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
    have hi1 := hi q hqc (continuousOn_univ.mp (hA1.uncurry_left q hqc))
    have hi2 := hi q hqc (continuousOn_univ.mp (hA2.uncurry_left q hqc))
    have hi3 := hi q hqc (continuousOn_univ.mp (hA3.uncurry_left q hqc))
    have hi4 := hi q hqc (continuousOn_univ.mp (hA4.uncurry_left q hqc))
    have hFi : Integrable (fun x => W q x * w q x) (ν q) := hi q hqc (hWs.mul hws)
    calc
      D q ≤ ∫ x, -2 * A1 q x - k * A2 q x + l * (A3 q x + A4 q x) +
          L * (W q x * w q x) ∂ν q := by
        apply integral_mono hDi
          ((((hi1.const_mul (-2)).sub (hi2.const_mul k)).add
            ((hi3.add hi4).const_mul l)).add (hFi.const_mul L))
        intro x
        simp only [Pi.add_apply, Pi.sub_apply]
        have hQ0 : 0 ≤ Q q x := normGradSqFun_nonneg (g q) (u q) x
        have hP0 : 0 ≤ P q x := normGradSqFun_nonneg (g q) (v q) x
        have hW0 : 0 ≤ W q x := mul_nonneg hQ0 (pow_nonneg hP0 _)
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
            (α ^ 2 - α) * W q x * V q x ≤
            -2 * Hu q x * P q x ^ (n + 2) - k * Q q x * P q x ^ (n + 1) * Hv q x +
              l * (Hu q x * Q q x + Hv q x * P q x ^ (2 * n + 3)) + L * W q x := by
          dsimp only [L]
          nlinarith only [hb, hsource, hαterm]
        have hh' := mul_le_mul_of_nonneg_right hh (Real.exp_pos (α * f q x)).le
        dsimp only [A1, A2, A3, A4, w] at hh' ⊢
        nlinarith only [hh']
      _ = -2 * G1 q - k * G2 q + l * (D1 q + D2 q) + L * F q := by
        rw [integral_add (f := fun x => -2 * A1 q x - k * A2 q x + l * (A3 q x + A4 q x))
          (g := fun x => L * (W q x * w q x))
          (((hi1.const_mul (-2)).sub (hi2.const_mul k)).add ((hi3.add hi4).const_mul l))
          (hFi.const_mul L),
          integral_add (f := fun x => -2 * A1 q x - k * A2 q x)
            (g := fun x => l * (A3 q x + A4 q x))
            ((hi1.const_mul (-2)).sub (hi2.const_mul k)) ((hi3.add hi4).const_mul l),
          integral_sub (f := fun x => -2 * A1 q x) (g := fun x => k * A2 q x)
            (hi1.const_mul (-2)) (hi2.const_mul k)]
        simp only [integral_const_mul, integral_add hi3 hi4, G1, G2, D1, D2, F]
  have hG1i := hG1c.intervalIntegrable_of_Icc (μ := volume) hsd
  have hG2i := hG2c.intervalIntegrable_of_Icc (μ := volume) hsd
  have hD1i := hD1c.intervalIntegrable_of_Icc (μ := volume) hsd
  have hD2i := hD2c.intervalIntegrable_of_Icc (μ := volume) hsd
  have hFi := hFc.intervalIntegrable_of_Icc (μ := volume) hsd
  have hupper : ContinuousOn
      (fun q => -2 * G1 q - k * G2 q + l * (D1 q + D2 q) + L * F q) (Icc s d) :=
    (((continuousOn_const.mul hG1c).sub (continuousOn_const.mul hG2c)).add
      (continuousOn_const.mul (hD1c.add hD2c))).add (continuousOn_const.mul hFc)
  have hFTC := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hsd hFc
    (fun q hq => (hFd q hq).hasDerivWithinAt) hupper.integrableOn_Icc hbound
  rw [intervalIntegral.integral_add
      (f := fun q => -2 * G1 q - k * G2 q + l * (D1 q + D2 q))
      (g := fun q => L * F q)
      (((hG1i.const_mul (-2)).sub (hG2i.const_mul k)).add ((hD1i.add hD2i).const_mul l))
      (hFi.const_mul L),
    intervalIntegral.integral_add (f := fun q => -2 * G1 q - k * G2 q)
      (g := fun q => l * (D1 q + D2 q))
      ((hG1i.const_mul (-2)).sub (hG2i.const_mul k)) ((hD1i.add hD2i).const_mul l),
    intervalIntegral.integral_sub (f := fun q => -2 * G1 q) (g := fun q => k * G2 q)
      (hG1i.const_mul (-2)) (hG2i.const_mul k)] at hFTC
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hD1i hD2i] at hFTC
  change IntervalIntegrable G1 volume s d ∧ IntervalIntegrable G2 volume s d ∧
    2 * (∫ q in s..d, G1 q) + k * (∫ q in s..d, G2 q) ≤
      F s - F d + l * ((∫ q in s..d, D1 q) + (∫ q in s..d, D2 q)) + L * (∫ q in s..d, F q)
  exact ⟨hG1i, hG2i, by linarith only [hFTC]⟩

end RicciFlow.Bamler.Entropy
