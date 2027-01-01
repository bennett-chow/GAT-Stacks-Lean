/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostStaticIntegral
import RicciFlow.Geometry.Curvature.RicciHessianCoercivity
import RicciFlow.Bamler.Structure.OriginalMacroAdjointL2
import RicciFlow.Bamler.Structure.MacroJacobianTimeCutoff
import RicciFlow.Analysis.Heat.Evolving.ProductEnergy

/-! # Original staticity gives small actual scalar square

The literal unit static test bounds the original Ricci energy. The actual
four-dimensional trace inequality gives scalar-square smallness on the fixed
macroscopic band, with the same flow, kernel and pole.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.Energy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Geometry.Operator
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff
universe u uE
namespace RicciFlow.Bamler.Structure
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
private local instance (X : ClosedUnitRicciSource.{u} E) :
    MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) :
    BorelSpace X.data.M := ⟨rfl⟩

/-- The actual scalar square on the original fixed band is small solely
from literal almost-staticity. Neither entropy nor a scalar-energy budget
is a supplier hypothesis. -/
theorem ClosedUnitRicciSource.original_macro_scalar_square_integrable_and_le
    (hdim : Module.finrank ℝ E = 4) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 8))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hstatic : X.almostStatic δ) :
    let g := X.data.S.base.metric
    let ν := fun t => conjugateKernelMeasure g X.kernel 0 X.data.basepoint t
    IntegrableOn (fun t => ∫ x, (metricScalarAt (g t) x) ^ 2 ∂ν t)
      (Icc (-4 : ℝ) (-1 / 2)) ∧
      (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, (metricScalarAt (g t) x) ^ 2 ∂ν t) ≤ 4 * δ := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let S := X.data.S
  let g := S.base.metric
  let K := X.kernel
  let a := X.kernelStart
  let D := Icc (-4 : ℝ) (-1 / 2)
  let ν := fun t => conjugateKernelMeasure g K 0 X.data.basepoint t
  let F := fun t => ∫ x, normSq0S (g t) x 2 (metricRicciAt (g t) x) ∂ν t
  let G := fun t => ∫ x, (metricScalarAt (g t) x) ^ 2 ∂ν t
  let s := splittingStart 0 δ 1
  let d := splittingEnd 0 δ 1
  have hK : IsEvolvingHeatKernel g a 0 K := by simpa only [g, S, K, a, htime] using X.isKernel
  have hJ' : Icc a 0 ⊆ X.domain.regular := by simpa only [a, htime] using hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have ha' : a ≤ s := by simpa only [a, s, htime] using ha
  have hδ1 : δ < 1 := hδ.2.trans_lt (by norm_num)
  have hord := splitting_time_order (T := (0 : ℝ)) hδ.1 hδ1 (by norm_num : (0 : ℝ) < 1)
  have hinv : 8 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have hsub : D ⊆ Icc s d := by
    intro t ht
    simp only [s, d, splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    constructor <;> linarith only [ht.1, ht.2, hinv, hδ.2]
  have hbandTime : Icc s d ⊆ Icc a 0 := fun t ht =>
    ⟨ha'.trans ht.1, ht.2.trans hord.2.le⟩
  have hcarrier : Icc s d ⊆ X.domain.carrier :=
    hbandTime.trans (hJ'.trans X.domain.regular_subset)
  have hFi : IntervalIntegrable F volume s d :=
    (integral_conjugate_ricciSq_integrable_and_eq S X.data.isSolution
      (Ioo_subset_Icc_self.trans hJ') hg hK ha' hord.1.le hord.2.le le_rfl
      hcarrier X.data.basepoint).1
  have hE := staticRicciEnergy_eq_ofReal_integral S X.data.isSolution hK hg
    (Ioo_subset_Icc_self.trans hJ') ha' le_rfl hcarrier hδ.1 hδ1
    (by norm_num : (0 : ℝ) < 1) X.data.basepoint
  have hstatic' : IsAlmostStatic S K 0 δ 1 X.data.basepoint := by
    simpa only [ClosedUnitRicciSource.almostStatic, S, K, htime] using hstatic
  have hbound : (∫ t in s..d, F t) ≤ δ := by
    have hh := hstatic'.ricci_energy
    rw [hE] at hh
    simp only [one_pow, one_mul] at hh
    exact (ENNReal.ofReal_le_ofReal_iff hδ.1.le).mp hh
  have hFsmall : IntegrableOn F D :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hord.1.le).mp hFi).mono_set hsub
  have hDtime := hsub.trans hbandTime
  have hRc : ContinuousOn (Function.uncurry (fun t x => metricScalarAt (g t) x))
      (D ×ˢ univ) := (contMDiffOn_scalar_of_joint_metric_normed g
    (hg.contMDiffOn.mono (prod_mono hDtime Subset.rfl))).continuousOn
  have hGc := hK.continuousOn_conjugate_moving_integral hg
    (ha'.trans_lt (hord.1.trans hord.2)) le_rfl X.data.basepoint hDtime
    (fun t x => (metricScalarAt (g t) x) ^ 2)
    ((hRc.pow 2).congr (fun _ _ => rfl))
  have hpoint (t : ℝ) (ht : t ∈ D) : G t ≤ 4 * F t := by
    let : IsProbabilityMeasure (ν t) := hK.isProbabilityMeasure_conjugate
      (hDtime ht).1 (hDtime ht).2 le_rfl X.data.basepoint
    have hRs : Continuous (fun x => metricScalarAt (g t) x) :=
      continuousOn_univ.mp (hRc.uncurry_left t ht)
    have hAs : Continuous (fun x => normSq0S (g t) x 2 (metricRicciAt (g t) x)) := by
      simpa only [metricRicci_apply] using
        (Tensor.RSTensor.normSq0S_smooth (g t) (metricRicci (g t))).continuous
    have hiR := (hRs.pow 2).integrable_of_hasCompactSupport (μ := ν t)
      (HasCompactSupport.of_compactSpace _)
    have hiA := hAs.integrable_of_hasCompactSupport (μ := ν t)
      (HasCompactSupport.of_compactSpace _)
    change (∫ x, (metricScalarAt (g t) x) ^ 2 ∂ν t) ≤
      4 * ∫ x, normSq0S (g t) x 2 (metricRicciAt (g t) x) ∂ν t
    rw [← integral_const_mul]
    apply integral_mono hiR (hiA.const_mul 4)
    intro x
    change (metricScalarAt (g t) x) ^ 2 ≤ 4 * normSq0S (g t) x 2 (metricRicciAt (g t) x)
    simpa only [hdim, Nat.cast_ofNat] using scalar_sq_le_dim_mul_normSq_ricci (g t) x
  have hFint : IntervalIntegrable F volume (-4) (-1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hFsmall
  have hFs : (∫ t in (-4 : ℝ)..(-1 / 2), F t) ≤ ∫ t in s..d, F t := by
    apply intervalIntegral.integral_mono_interval
      (hsub (by norm_num [D] : (-4 : ℝ) ∈ D)).1 (by norm_num)
      (hsub (by norm_num [D] : (-1 / 2 : ℝ) ∈ D)).2
      (Filter.Eventually.of_forall (fun t => integral_nonneg
        (fun x => normSq0S_nonneg _ _ _ _))) hFi
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (-4 : ℝ) ≤ -1 / 2)
    (hGc.intervalIntegrable_of_Icc (by norm_num)) (hFint.const_mul 4) hpoint
  rw [intervalIntegral.integral_const_mul] at hmono
  exact ⟨hGc.integrableOn_Icc, hmono.trans (mul_le_mul_of_nonneg_left
    (hFs.trans hbound) (by norm_num))⟩
end RicciFlow.Bamler.Structure
