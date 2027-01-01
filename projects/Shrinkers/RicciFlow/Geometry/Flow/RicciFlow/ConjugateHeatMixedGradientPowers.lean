/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.HeatMixedGradientPowers
import RicciFlow.Geometry.Operator.Hessian.NormContinuity
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.Analysis.Parabolic.WithinHeatResidual
import RicciFlow.Analysis.Heat.Evolving.KernelExpectationLocal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Mixed gradient-power Hessian energy on the original closed band

The accepted mixed-gradient inequality integrates against the actual
supplied conjugate kernel. Both Hessian energies, both endpoint traces,
and both diagonal source energies remain explicit. The coincident band
and terminal Dirac trace are included without extending either heat function.
This is the unweighted even `p = 2n+4` energy ingredient of
`eq_int_nab2nab_p` in Bamler III, arXiv:2009.03243v2,
`Prop_properties_splitting_map`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Parabolic RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Integrated mixed-gradient Hessian dissipation with both actual endpoint traces. -/
theorem conjugate_heat_mixed_gradient_power_energy_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d ≤ T) (hTb : T ≤ b)
    (hflow : Ioo s d ⊆ J.regular) (hcarrier : Icc s d ⊆ J.carrier)
    (p : M) (u v : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (Icc s d ×ˢ univ))
    (hheat_u : ∀ q ∈ Ioo s d, ∀ x, HasDerivAt (fun r => u r x)
      (sliceLaplacian S.base.metric q (u q) x) q)
    (hheat_v : ∀ q ∈ Ioo s d, ∀ x, HasDerivAt (fun r => v r x)
      (sliceLaplacian S.base.metric q (v q) x) q)
    (n : ℕ) :
    2 * (∫ q in s..d, ∫ x,
      normSq0S (S.base.metric q) x 2 (hessTensorAt (S.base.metric q) (u q) x) *
        normGradSqFun (S.base.metric q) (v q) x ^ (n + 2)
        ∂conjugateKernelMeasure S.base.metric K T p q) +
    2 * (n + 2 : ℝ) * (∫ q in s..d, ∫ x,
      normGradSqFun (S.base.metric q) (u q) x *
        normGradSqFun (S.base.metric q) (v q) x ^ (n + 1) *
        normSq0S (S.base.metric q) x 2 (hessTensorAt (S.base.metric q) (v q) x)
        ∂conjugateKernelMeasure S.base.metric K T p q) ≤
    (∫ x, normGradSqFun (S.base.metric s) (u s) x *
      normGradSqFun (S.base.metric s) (v s) x ^ (n + 2)
      ∂conjugateKernelMeasure S.base.metric K T p s) -
    (∫ x, normGradSqFun (S.base.metric d) (u d) x *
      normGradSqFun (S.base.metric d) (v d) x ^ (n + 2)
      ∂conjugateKernelMeasure S.base.metric K T p d) +
    4 * (n + 2 : ℝ) * ((∫ q in s..d, ∫ x,
      normSq0S (S.base.metric q) x 2 (hessTensorAt (S.base.metric q) (u q) x) *
        normGradSqFun (S.base.metric q) (u q) x
        ∂conjugateKernelMeasure S.base.metric K T p q) +
      ∫ q in s..d, ∫ x,
        normSq0S (S.base.metric q) x 2 (hessTensorAt (S.base.metric q) (v q) x) *
          normGradSqFun (S.base.metric q) (v q) x ^ (2 * n + 3)
          ∂conjugateKernelMeasure S.base.metric K T p q) := by
  rcases hsd.eq_or_lt with rfl | hsd'
  · simp only [intervalIntegral.integral_same, mul_zero, sub_self, add_zero, le_refl]
  let g := S.base.metric
  let ν := fun q => conjugateKernelMeasure g K T p q
  let Q := fun q => normGradSqFun (g q) (u q)
  let P := fun q => normGradSqFun (g q) (v q)
  let Hu := fun q x => normSq0S (g q) x 2 (hessTensorAt (g q) (u q) x)
  let Hv := fun q x => normSq0S (g q) x 2 (hessTensorAt (g q) (v q) x)
  let W := fun q x => Q q x * P q x ^ (n + 2)
  let D₁ := fun q x => Hu q x * P q x ^ (n + 2)
  let D₂ := fun q x => Q q x * P q x ^ (n + 1) * Hv q x
  let D₃ := fun q x => Hu q x * Q q x
  let D₄ := fun q x => Hv q x * P q x ^ (2 * n + 3)
  let F := fun q => ∫ x, W q x ∂ν q
  let A := fun q => ∫ x, D₁ q x ∂ν q
  let B := fun q => ∫ x, D₂ q x ∂ν q
  let C := fun q => ∫ x, D₃ q x ∂ν q
  let D := fun q => ∫ x, D₄ q x ∂ν q
  let k := 2 * (n + 2 : ℝ)
  let l := 4 * (n + 2 : ℝ)
  let R := fun q x => derivWithin (fun r => W r x) (Icc s d) q -
    sliceLaplacian g q (W q) x
  have htime : Icc s d ⊆ Icc a T := fun q hq => ⟨has.trans hq.1, hq.2.trans hdT⟩
  have haT : a < T := has.trans_lt (hsd'.trans_le hdT)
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
  have hHu : ContinuousOn (Function.uncurry Hu) (Icc s d ×ˢ univ) :=
    hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc hsd')
      hmetric (hS.smoothMetric.metricTensor_cont.mono hcarrier) u hu
  have hHv : ContinuousOn (Function.uncurry Hv) (Icc s d ×ˢ univ) :=
    hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc hsd')
      hmetric (hS.smoothMetric.metricTensor_cont.mono hcarrier) v hv
  have hD₁ : ContinuousOn (Function.uncurry D₁) (Icc s d ×ˢ univ) :=
    hHu.mul (hP.continuousOn.pow _)
  have hD₂ : ContinuousOn (Function.uncurry D₂) (Icc s d ×ˢ univ) :=
    (hQ.continuousOn.mul (hP.continuousOn.pow _)).mul hHv
  have hD₃ : ContinuousOn (Function.uncurry D₃) (Icc s d ×ˢ univ) := hHu.mul hQ.continuousOn
  have hD₄ : ContinuousOn (Function.uncurry D₄) (Icc s d ×ˢ univ) :=
    hHv.mul (hP.continuousOn.pow _)
  have hRc : ContinuousOn (Function.uncurry R) (Icc s d ×ˢ univ) :=
    (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc hsd') hmetric hW).continuousOn
  have hFc : ContinuousOn F (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime W hW.continuousOn
  have hAc : ContinuousOn A (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime D₁ hD₁
  have hBc : ContinuousOn B (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime D₂ hD₂
  have hCc : ContinuousOn C (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime D₃ hD₃
  have hDc : ContinuousOn D (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime D₄ hD₄
  have hi (q : ℝ) (hq : q ∈ Icc s d) {f : M → ℝ} (hf : Continuous f) :
      Integrable f (ν q) := by
    let : IsProbabilityMeasure (ν q) :=
      hK.isProbabilityMeasure_conjugate (htime hq).1 (htime hq).2 hTb p
    exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hui := hu.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hvi := hv.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hFd (q : ℝ) (hq : q ∈ Ioo s d) : HasDerivAt F (∫ x, R q x ∂ν q) q := by
    have hd := conjugateKernelMeasure_integral_hasDerivAt_on hg hK isOpen_Ioo
      (fun r (hr : r ∈ Ioo s d) => ⟨has.trans_lt hr.1, hr.2.trans_le hdT⟩) hq hTb p
      (ψ := W) (hW.mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
    apply hd.congr_deriv
    simp only [R, ν, g, derivWithin_of_mem_nhds (Icc_mem_nhds hq.1 hq.2)]
  have hbound (q : ℝ) (hq : q ∈ Ioo s d) :
      (∫ x, R q x ∂ν q) ≤ -2 * A q - k * B q + l * (C q + D q) := by
    have hqc : q ∈ Icc s d := Ioo_subset_Icc_self hq
    have hri := hi q hqc (continuousOn_univ.mp (hRc.uncurry_left q hqc))
    have hi₁ := hi q hqc (continuousOn_univ.mp (hD₁.uncurry_left q hqc))
    have hi₂ := hi q hqc (continuousOn_univ.mp (hD₂.uncurry_left q hqc))
    have hi₃ := hi q hqc (continuousOn_univ.mp (hD₃.uncurry_left q hqc))
    have hi₄ := hi q hqc (continuousOn_univ.mp (hD₄.uncurry_left q hqc))
    calc
      _ ≤ ∫ x, -2 * D₁ q x - k * D₂ q x + l * (D₃ q x + D₄ q x) ∂ν q := by
        apply integral_mono hri
          (((hi₁.const_mul (-2)).sub (hi₂.const_mul k)).add ((hi₃.add hi₄).const_mul l))
        intro x
        change R q x ≤ -2 * D₁ q x - k * D₂ q x + l * (D₃ q x + D₄ q x)
        dsimp only [R]
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds hq.1 hq.2)]
        simpa only [W, D₁, D₂, D₃, D₄, Q, P, Hu, Hv, k, l, g, mul_assoc] using
          heat_mixed_gradient_power_le S hS hg has (hdT.trans hTb) hflow
            u v hui hvi hq (hheat_u q hq) (hheat_v q hq) n x
      _ = -2 * A q - k * B q + l * (C q + D q) := by
        rw [integral_add (f := fun x => -2 * D₁ q x - k * D₂ q x)
          (g := fun x => l * (D₃ q x + D₄ q x))
          ((hi₁.const_mul (-2)).sub (hi₂.const_mul k)) ((hi₃.add hi₄).const_mul l),
          integral_sub (f := fun x => -2 * D₁ q x) (g := fun x => k * D₂ q x)
            (hi₁.const_mul (-2)) (hi₂.const_mul k)]
        simp only [integral_const_mul, integral_add hi₃ hi₄, A, B, C, D]
  have hAi := hAc.intervalIntegrable_of_Icc (μ := volume) hsd
  have hBi := hBc.intervalIntegrable_of_Icc (μ := volume) hsd
  have hCi := hCc.intervalIntegrable_of_Icc (μ := volume) hsd
  have hDi := hDc.intervalIntegrable_of_Icc (μ := volume) hsd
  have hupper : ContinuousOn (fun q => -2 * A q - k * B q + l * (C q + D q)) (Icc s d) :=
    ((continuousOn_const.mul hAc).sub (continuousOn_const.mul hBc)).add
      (continuousOn_const.mul (hCc.add hDc))
  have hFTC := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hsd hFc
    (fun q hq => (hFd q hq).hasDerivWithinAt) hupper.integrableOn_Icc hbound
  rw [intervalIntegral.integral_add (f := fun q => -2 * A q - k * B q)
      (g := fun q => l * (C q + D q))
      ((hAi.const_mul (-2)).sub (hBi.const_mul k)) ((hCi.add hDi).const_mul l),
    intervalIntegral.integral_sub (f := fun q => -2 * A q) (g := fun q => k * B q)
      (hAi.const_mul (-2)) (hBi.const_mul k)] at hFTC
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hCi hDi] at hFTC
  change 2 * (∫ q in s..d, A q) + k * (∫ q in s..d, B q) ≤
    F s - F d + l * ((∫ q in s..d, C q) + ∫ q in s..d, D q)
  linarith only [hFTC]

end DifferentialGeometry.PDE.RicciFlow
