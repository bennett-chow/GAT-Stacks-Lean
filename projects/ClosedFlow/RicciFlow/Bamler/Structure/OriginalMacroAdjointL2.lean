/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalMacroAdjointEnergy
import RicciFlow.Bamler.Structure.MacroAdjointCoefficient
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FunProp

/-! # Original-row L2 control of the actual weighted-adjoint coefficient

The unit entropy and literal staticity produce the deep entropy and complete
improved energy budget. Actual dimension-four scalar trace and the cutoff
bounds then control the coefficient multiplying the signed Jacobian defect.
No deep entropy, coefficient bound, or weighted energy is a supplier premise.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Bamler.Structure

section Coefficient
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual coefficient in the exponential-weight adjoint identity for
`ψ=χ(t)(U-1)` in dimension four, at terminal time zero. -/
def fourDimensionalMacroAdjointCoefficient
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (p : M) (χ : ℝ → ℝ) (α : ℝ) (t : ℝ) (x : M) : ℝ :=
  deriv χ t + χ t * (α * (2 / (-t) - metricScalarAt (g t) x) +
    (α ^ 2 - α) * normGradSqFun (g t) (kernelPotential g K t 0 p) x)
end Coefficient

/-- A positive bound depending only on the original entropy budget and
cutoff derivative bound, before any source or splitting scale is chosen. -/
def macroAdjointL2Constant (A Cχ : ℝ) : ℝ :=
  (16 * Cχ ^ 2 + 64) *
    (max 0 (improvedL2TimeConstant 4 (A + 2 * Real.log 36) *
      |Real.log (1 / 10)|) + 1)

theorem macroAdjointL2Constant_pos (A Cχ : ℝ) : 0 < macroAdjointL2Constant A Cχ := by
  have hh : 0 ≤ max 0 (improvedL2TimeConstant 4 (A + 2 * Real.log 36) *
      |Real.log (1 / 10)|) := le_max_left _ _
  dsimp only [macroAdjointL2Constant]
  positivity

universe u uE
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- The exact original-row adjoint coefficient is time-integrable in L2 and
has a bound fixed by A and the cutoff derivative. It uses the SAME original
kernel, metric and pole. No almost-selfsimilarity or splitting is required. -/
theorem ClosedUnitRicciSource.original_macro_adjoint_coefficient_l2
    (hdim : Module.finrank ℝ E = 4) (A Cχ : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ α : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 8))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    (hα : α ∈ Icc (0 : ℝ) (1 / 30720))
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχrange : ∀ t ∈ Icc (-4 : ℝ) (-1 / 2), χ t ∈ Icc (0 : ℝ) 1)
    (hχder : ∀ t ∈ Icc (-4 : ℝ) (-1 / 2), |deriv χ t| ≤ Cχ) :
    let f := fun t => kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint
    let ν := fun t => conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t
    let B := fourDimensionalMacroAdjointCoefficient
      X.data.S.base.metric X.kernel X.data.basepoint χ α
    IntervalIntegrable (fun t => ∫ x, B t x ^ 2 * Real.exp (2 * α * f t x) ∂ν t)
      volume (-4) (-1 / 2) ∧
      (∫ t in (-4 : ℝ)..(-1 / 2),
        ∫ x, B t x ^ 2 * Real.exp (2 * α * f t x) ∂ν t) ≤ macroAdjointL2Constant A Cχ := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let S := X.data.S
  let g := S.base.metric
  let K := X.kernel
  let a := X.kernelStart
  let ν := fun t => conjugateKernelMeasure g K 0 X.data.basepoint t
  let f := fun t => kernelPotential g K t 0 X.data.basepoint
  let q := fun t => normGradSqFun (g t) (f t)
  let e := fun t x => Real.exp (2 * α * f t x)
  let Edens := fun t x => ((-t) * normSq0S (g t) x 2 (metricRicciAt (g t) x) +
    (-t) * normSq0S (g t) x 2 (hessTensorAt (g t) (f t) x) + q t x +
    (-t) * q t x ^ 2 + (1 / (-t)) * Real.exp (α * f t x) + 1 / (-t)) * e t x
  let F := fun t => ∫ x, Edens t x ∂ν t
  let B := fourDimensionalMacroAdjointCoefficient g K X.data.basepoint χ α
  let G := fun t => ∫ x, B t x ^ 2 * e t x ∂ν t
  let C0 := 16 * Cχ ^ 2 + 64
  let C1 := improvedL2TimeConstant 4 (A + 2 * Real.log 36) * |Real.log (1 / 10)|
  let D := Icc (-4 : ℝ) (-1 / 2)
  have hC0 : 0 < C0 := by dsimp only [C0]; positivity
  have hbudget := X.original_macro_adjoint_energy_integrable_and_le
    hdim A htime hδ ha hJ hN hstatic hα
  change IntervalIntegrable F volume (-22 / 5) (-2 / 5) ∧
    (∫ t in (-22 / 5)..(-2 / 5), F t) ≤ C1 at hbudget
  have hinv : 8 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha8 : a ≤ -8 := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    change a ≤ _ at hh
    linarith only [hh, hinv]
  have hK : IsEvolvingHeatKernel g a 0 K := by
    simpa only [g, S, K, a, htime] using X.isKernel
  have hJ' : Icc a 0 ⊆ X.domain.regular := by simpa only [a, htime] using hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have htime : D ⊆ Icc a 0 := fun t ht =>
    ⟨by linarith only [ha8, ht.1], by linarith only [ht.2]⟩
  have hbefore : D ⊆ Ico a 0 := fun t ht =>
    ⟨(htime ht).1, by linarith only [ht.2]⟩
  have hmetric := hg.contMDiffOn.mono (prod_mono htime Subset.rfl)
  have hf := (kernelPotential_contMDiffOn_earlier hK le_rfl X.data.basepoint).mono
    (prod_mono hbefore Subset.rfl)
  have hq : ContinuousOn (Function.uncurry q) (D ×ˢ univ) := by
    have hh := (contMDiffOn_gradient_energy_of_joint_metric_within_normed
      g (u := f) hmetric hf).continuousOn
    apply hh.congr
    intro z _hz
    simp only [q, Function.uncurry, normGradSqFun, gradient_eq_gradFun]
  have hR := (contMDiffOn_scalar_of_joint_metric_normed g hmetric).continuousOn
  have hτ : ContinuousOn (fun p : ℝ × X.data.M => -p.1) (D ×ˢ univ) :=
    continuous_fst.neg.continuousOn
  have hτne : ∀ p ∈ D ×ˢ (univ : Set X.data.M), (-p.1) ≠ 0 := by
    intro p hp
    have hh := hp.1.2
    linarith only [hh]
  have hτdiv : ContinuousOn (fun p : ℝ × X.data.M => 2 / (-p.1)) (D ×ˢ univ) :=
    continuousOn_const.div hτ hτne
  have hχc : ContinuousOn (fun p : ℝ × X.data.M => χ p.1) (D ×ˢ univ) :=
    (hχ.continuous.comp continuous_fst).continuousOn
  have hχdc : ContinuousOn (fun p : ℝ × X.data.M => deriv χ p.1) (D ×ˢ univ) :=
    ((hχ.continuous_deriv (by simp)).comp continuous_fst).continuousOn
  have hBc : ContinuousOn (Function.uncurry B) (D ×ˢ univ) := by
    exact (hχdc.add (hχc.mul ((continuousOn_const.mul (hτdiv.sub hR)).add
      (continuousOn_const.mul hq)))).congr (fun _ _ => rfl)
  have hec : ContinuousOn (Function.uncurry e) (D ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (hf.continuousOn.const_mul (2 * α))
  have hGc : ContinuousOn (Function.uncurry (fun t x => B t x ^ 2 * e t x))
      (D ×ˢ univ) := (hBc.pow 2).mul hec
  have hGmean := hK.continuousOn_conjugate_moving_integral hg
    (by linarith only [ha8] : a < 0) le_rfl X.data.basepoint htime
    (fun t x => B t x ^ 2 * e t x) hGc
  have hGint : IntervalIntegrable G volume (-4) (-1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hGmean.integrableOn_Icc
  have hFbig : IntegrableOn F (Icc (-22 / 5 : ℝ) (-2 / 5)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp hbudget.1
  have hFsmall : IntegrableOn F D := hFbig.mono_set
    (Icc_subset_Icc (by norm_num) (by norm_num))
  have hFint : IntervalIntegrable F volume (-4) (-1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hFsmall
  have hpoint (t : ℝ) (ht : t ∈ D) : G t ≤ C0 * F t := by
    let _ : IsProbabilityMeasure (ν t) := hK.isProbabilityMeasure_conjugate
      (htime ht).1 (hbefore ht).2.le le_rfl X.data.basepoint
    have hft : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (f t) :=
      hf.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun x => ⟨ht, mem_univ x⟩)
    have hA : Continuous (fun x => normSq0S (g t) x 2 (metricRicciAt (g t) x)) := by
      simpa only [metricRicci_apply] using
        (Tensor.RSTensor.normSq0S_smooth (g t) (metricRicci (g t))).continuous
    have hH := (normSq_hessTensorAt_contMDiff (g t) hft).continuous
    have hQ : Continuous (q t) := (normGradSqFun_contMDiff (g t) hft).continuous
    have hfc : Continuous (f t) := hft.continuous
    have he : Continuous (e t) := Real.continuous_exp.comp (hfc.const_mul (2 * α))
    have hEt : Continuous (Edens t) := by dsimp only [Edens]; fun_prop
    have hBt : Continuous (fun x => B t x ^ 2 * e t x) :=
      hGc.comp_continuous (continuous_const.prodMk continuous_id)
        (fun x => ⟨ht, mem_univ x⟩)
    have hiE := hEt.integrable_of_hasCompactSupport (μ := ν t)
      (HasCompactSupport.of_compactSpace _)
    have hiB := hBt.integrable_of_hasCompactSupport (μ := ν t)
      (HasCompactSupport.of_compactSpace _)
    change (∫ x, B t x ^ 2 * e t x ∂ν t) ≤ C0 * ∫ x, Edens t x ∂ν t
    rw [← integral_const_mul]
    apply integral_mono hiB (hiE.const_mul C0)
    intro x
    have hτt : -t ∈ Icc (1 / 2 : ℝ) 4 := by
      constructor <;> linarith only [ht.1, ht.2]
    have hB := actual_macro_adjoint_coefficient_sq_le hdim (g t) (f t) x hτt
      (show α ∈ Icc (0 : ℝ) 1 from ⟨hα.1, hα.2.trans (by norm_num)⟩)
      (hχrange t ht) (hχder t ht)
    have hbase : (-t) * normSq0S (g t) x 2 (metricRicciAt (g t) x) +
        (-t) * q t x ^ 2 + 1 / (-t) ≤
        (-t) * normSq0S (g t) x 2 (metricRicciAt (g t) x) +
          (-t) * normSq0S (g t) x 2 (hessTensorAt (g t) (f t) x) + q t x +
          (-t) * q t x ^ 2 + (1 / (-t)) * Real.exp (α * f t x) + 1 / (-t) := by
      have hτ0 : 0 ≤ -t := le_trans (by norm_num) hτt.1
      have hH0 := mul_nonneg hτ0 (normSq0S_nonneg (g t) x 2 (hessTensorAt (g t) (f t) x))
      have hQ0 := normGradSqFun_nonneg (g t) (f t) x
      have he0 := mul_nonneg (div_nonneg zero_le_one hτ0) (Real.exp_nonneg (α * f t x))
      linarith only [hH0, hQ0, he0]
    have hh := (hB.trans (mul_le_mul_of_nonneg_left hbase hC0.le))
    have hh' := mul_le_mul_of_nonneg_right hh (Real.exp_nonneg (2 * α * f t x))
    simpa only [B, fourDimensionalMacroAdjointCoefficient, C0, Edens, e, q, mul_assoc] using hh'
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc (-22 / 5 : ℝ) (-2 / 5))] F := by
    change ∀ᵐ t ∂volume.restrict (Ioc (-22 / 5 : ℝ) (-2 / 5)), 0 ≤ F t
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [] with t
    intro ht
    apply integral_nonneg
    intro x
    have hτ0 : 0 ≤ -t := by linarith only [ht.2]
    have hA0 := normSq0S_nonneg (g t) x 2 (metricRicciAt (g t) x)
    have hH0 := normSq0S_nonneg (g t) x 2 (hessTensorAt (g t) (f t) x)
    have hQ0 := normGradSqFun_nonneg (g t) (f t) x
    dsimp only [Edens, e]
    positivity
  have hsub := intervalIntegral.integral_mono_interval (by norm_num : (-22 / 5 : ℝ) ≤ -4)
    (by norm_num : (-4 : ℝ) ≤ -1 / 2) (by norm_num : (-1 / 2 : ℝ) ≤ -2 / 5)
    hnonneg hbudget.1
  have hmajor := intervalIntegral.integral_mono_on (by norm_num : (-4 : ℝ) ≤ -1 / 2)
    hGint (hFint.const_mul C0) hpoint
  rw [intervalIntegral.integral_const_mul] at hmajor
  refine ⟨hGint, hmajor.trans ?_⟩
  calc
    C0 * ∫ t in (-4 : ℝ)..(-1 / 2), F t ≤ C0 * C1 :=
      mul_le_mul_of_nonneg_left (hsub.trans hbudget.2) hC0.le
    _ ≤ C0 * (max 0 C1 + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [le_max_right (0 : ℝ) C1]) hC0.le
    _ = macroAdjointL2Constant A Cχ := rfl

end RicciFlow.Bamler.Structure
