/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.HeatGradientCoordinatePower
import RicciFlow.Geometry.Operator.Hessian.NormContinuity
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.Analysis.Parabolic.WithinHeatResidual
import RicciFlow.Analysis.Heat.Evolving.KernelExpectationLocal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Coordinate-weighted Hessian energy on the original closed band

The actual pointwise Ricci-flow estimate integrates against the supplied
conjugate kernel, with both endpoint gradient energies. Closed-band
continuity includes the terminal kernel trace; coincident endpoints are
handled before using unique differentiability of the time interval.
This is the even-coordinate-power energy step leading to `eq_nab2_no_nab`
in Bamler III, arXiv:2009.03243v2, `Prop_properties_splitting_map`.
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

/-- The actual integrated coordinate-weighted Hessian bound, with both endpoint traces. -/
theorem conjugate_heat_gradient_coordinate_power_energy_le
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
    (∫ q in s..d, ∫ x, normSq0S (S.base.metric q) x 2
        (hessTensorAt (S.base.metric q) (u q) x) * v q x ^ (2 * n + 2)
        ∂conjugateKernelMeasure S.base.metric K T p q) ≤
    (∫ x, normGradSqFun (S.base.metric s) (u s) x * v s x ^ (2 * n + 2)
      ∂conjugateKernelMeasure S.base.metric K T p s) -
    (∫ x, normGradSqFun (S.base.metric d) (u d) x * v d x ^ (2 * n + 2)
      ∂conjugateKernelMeasure S.base.metric K T p d) +
    16 * (n + 1 : ℝ) ^ 2 * (∫ q in s..d, ∫ x,
      normGradSqFun (S.base.metric q) (u q) x * v q x ^ (2 * n) *
        normGradSqFun (S.base.metric q) (v q) x
        ∂conjugateKernelMeasure S.base.metric K T p q) := by
  rcases hsd.eq_or_lt with rfl | hsd'
  · simp only [intervalIntegral.integral_same, mul_zero, sub_self, add_zero, le_refl]
  let g := S.base.metric
  let ν := fun q => conjugateKernelMeasure g K T p q
  let Q := fun q => normGradSqFun (g q) (u q)
  let P := fun q => normGradSqFun (g q) (v q)
  let W := fun q x => Q q x * v q x ^ (2 * n + 2)
  let HW := fun q x => normSq0S (g q) x 2 (hessTensorAt (g q) (u q) x) *
    v q x ^ (2 * n + 2)
  let U := fun q x => Q q x * v q x ^ (2 * n) * P q x
  let F := fun q => ∫ x, W q x ∂ν q
  let A := fun q => ∫ x, HW q x ∂ν q
  let B := fun q => ∫ x, U q x ∂ν q
  let C := 16 * (n + 1 : ℝ) ^ 2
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
      (Icc s d ×ˢ univ) := hQ.mul (hv.pow _)
  have hUc : ContinuousOn (Function.uncurry U) (Icc s d ×ˢ univ) :=
    ((hQ.mul (hv.pow _)).mul hP).continuousOn
  have hHc := hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc hsd')
    hmetric (hS.smoothMetric.metricTensor_cont.mono hcarrier) u hu
  have hHWc : ContinuousOn (Function.uncurry HW) (Icc s d ×ˢ univ) :=
    hHc.mul (hv.continuousOn.pow _)
  have hRc : ContinuousOn (Function.uncurry R) (Icc s d ×ˢ univ) :=
    (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc hsd') hmetric hW).continuousOn
  have hFc : ContinuousOn F (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime W hW.continuousOn
  have hAc : ContinuousOn A (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime HW hHWc
  have hBc : ContinuousOn B (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime U hUc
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
      (∫ x, R q x ∂ν q) ≤ -A q + C * B q := by
    have hqc : q ∈ Icc s d := Ioo_subset_Icc_self hq
    have hri := hi q hqc (continuousOn_univ.mp (hRc.uncurry_left q hqc))
    have hai := hi q hqc (continuousOn_univ.mp (hHWc.uncurry_left q hqc))
    have hbi := hi q hqc (continuousOn_univ.mp (hUc.uncurry_left q hqc))
    calc
      _ ≤ ∫ x, -HW q x + C * U q x ∂ν q := by
        apply integral_mono hri (hai.neg.add (hbi.const_mul C))
        intro x
        change R q x ≤ -HW q x + C * U q x
        dsimp only [R]
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds hq.1 hq.2)]
        simpa only [W, HW, U, Q, P, C, g, neg_mul, mul_assoc] using
          heat_gradient_coordinate_power_le S hS hg has (hdT.trans hTb) hflow
            u v hui hvi hq (hheat_u q hq) (hheat_v q hq) n x
      _ = -A q + C * B q := by
        rw [integral_add (f := fun x => -HW q x) (g := fun x => C * U q x)
          hai.neg (hbi.const_mul C), integral_neg, integral_const_mul]
  have hAi := hAc.intervalIntegrable_of_Icc (μ := volume) hsd
  have hBi := hBc.intervalIntegrable_of_Icc (μ := volume) hsd
  have hupper : ContinuousOn (fun q => -A q + C * B q) (Icc s d) :=
    hAc.neg.add (continuousOn_const.mul hBc)
  have hFTC := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hsd hFc
    (fun q hq => (hFd q hq).hasDerivWithinAt) hupper.integrableOn_Icc hbound
  rw [intervalIntegral.integral_add (f := fun q => -A q) (g := fun q => C * B q)
      hAi.neg (hBi.const_mul C),
    intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hFTC
  change (∫ q in s..d, A q) ≤ F s - F d + C * (∫ q in s..d, B q)
  linarith only [hFTC]

end DifferentialGeometry.PDE.RicciFlow
