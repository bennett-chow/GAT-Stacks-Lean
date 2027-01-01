/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.HessianIntegrability
import CheegerColdingNaber.Geometry.Metric.GradientIntegrability
import CheegerColdingNaber.MeasureTheory.SqrtMean

/-! Actual Hessian contractions from normalized L² energies and relative volume.
Source: CN15 published (3.112)--(3.116); smooth compact buffers supply integrability. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal ProbabilityTheory

namespace DifferentialGeometry
open Bundle Manifold Geometry.Operator Geometry.Connection Tensor0SBundle
open scoped Manifold ContDiff _root_.Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]

/-- Actual normalized Hessian-gradient contractions are controlled by normalized
Hessian L² energies; smoothness on a compact buffer supplies integrability. -/
theorem lintegral_cond_hessian_contraction_le_of_energy
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {U K V : Set M}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hVK : V ⊆ K)
    (hV : MeasurableSet V) (hV0 : μ V ≠ 0)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U)
    {L B εf εh : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) (hεf : 0 ≤ εf) (hεh : 0 ≤ εh)
    (hfg : ∀ x ∈ V, Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) ≤ L)
    (hhg : ∀ x ∈ V, Real.sqrt (g.inner x (gradFun g h x) (gradFun g h x)) ≤ B)
    (hEf : (∫ x, normSq0S g x 2 (hessTensorAt g f x) ∂μ[|V]) ≤ εf ^ 2)
    (hEh : (∫ x, normSq0S g x 2 (hessTensorAt g h x) ∂μ[|V]) ≤ εh ^ 2) :
    (∫⁻ z, ENNReal.ofReal (Real.sqrt (normSq0S g z 2 (hessTensorAt g f z)) *
        Real.sqrt (g.inner z (gradFun g h z) (gradFun g h z)) +
        Real.sqrt (normSq0S g z 2 (hessTensorAt g h z)) *
        Real.sqrt (g.inner z (gradFun g f z) (gradFun g f z))) ∂μ[|V]) ≤
      ENNReal.ofReal (B * εf + L * εh) := by
  have hVfin : μ V ≠ ⊤ := (measure_mono hVK).trans_lt hK.measure_lt_top |>.ne
  let : IsProbabilityMeasure μ[|V] := cond_isProbabilityMeasure_of_finite hV0 hVfin
  have hint {F : M → ℝ} (hF : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F U) :
      Integrable (fun x => normSq0S g x 2 (hessTensorAt g F x)) μ[|V] := by
    have hi := integrableOn_normSq_hessTensorAt_of_contMDiffOn g hU hK hKU hVK hF (μ := μ)
    simpa only [ProbabilityTheory.cond, Measure.restrict_apply_univ] using hi.to_average
  have hfm := lintegral_sqrt_le_of_integral_le_sq (hint hf)
    (Eventually.of_forall fun x => normSq0S_nonneg g x 2 _)
    hεf hEf
  have hhm := lintegral_sqrt_le_of_integral_le_sq (hint hh)
    (Eventually.of_forall fun x => normSq0S_nonneg g x 2 _)
    hεh hEh
  have hfmeas :=
    (Real.continuous_sqrt.measurable.comp_aemeasurable (hint hf).aemeasurable).ennreal_ofReal
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal B * ENNReal.ofReal
        (Real.sqrt (normSq0S g z 2 (hessTensorAt g f z))) +
        ENNReal.ofReal L * ENNReal.ofReal
        (Real.sqrt (normSq0S g z 2 (hessTensorAt g h z))) ∂μ[|V] := by
      apply lintegral_mono_ae
      filter_upwards [ae_cond_mem hV] with z hz
      rw [← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_mul hL,
        ← ENNReal.ofReal_add (by positivity : 0 ≤ B *
          Real.sqrt (normSq0S g z 2 (hessTensorAt g f z)))
          (mul_nonneg hL (Real.sqrt_nonneg _))]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ Real.sqrt (normSq0S g z 2 (hessTensorAt g f z)) * B +
            Real.sqrt (normSq0S g z 2 (hessTensorAt g h z)) * L :=
          add_le_add (mul_le_mul_of_nonneg_left (hhg z hz) (Real.sqrt_nonneg _))
            (mul_le_mul_of_nonneg_left (hfg z hz) (Real.sqrt_nonneg _))
        _ = _ := by ring
    _ = ENNReal.ofReal B * (∫⁻ z, ENNReal.ofReal
        (Real.sqrt (normSq0S g z 2 (hessTensorAt g f z))) ∂μ[|V]) +
        ENNReal.ofReal L * (∫⁻ z, ENNReal.ofReal
        (Real.sqrt (normSq0S g z 2 (hessTensorAt g h z))) ∂μ[|V]) := by
      rw [lintegral_add_left'
        (f := fun z => ENNReal.ofReal B * ENNReal.ofReal
          (Real.sqrt (normSq0S g z 2 (hessTensorAt g f z))))
        (aemeasurable_const.mul hfmeas),
        lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp)]
    _ ≤ ENNReal.ofReal B * ENNReal.ofReal εf + ENNReal.ofReal L * ENNReal.ofReal εh :=
      add_le_add (mul_le_mul' le_rfl hfm) (mul_le_mul' le_rfl hhm)
    _ = _ := by rw [← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_mul hL,
      ENNReal.ofReal_add (mul_nonneg hB hεf) (mul_nonneg hL hεh)]
/-- Relative volume comparison converts actual enlarged-region Hessian energies
to the source normalization, without an absolute noncollapse assumption. -/
theorem inv_mass_mul_lintegral_hessian_contraction_le_of_energy
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {U K V S : Set M}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hVK : V ⊆ K)
    (hV : MeasurableSet V) (hSV : S ⊆ V)
    (hS0 : μ S ≠ 0) (hSfin : μ S ≠ ⊤) {D : ℝ≥0∞} (hmass : μ V ≤ D * μ S)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U)
    {L B εf εh : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) (hεf : 0 ≤ εf) (hεh : 0 ≤ εh)
    (hfg : ∀ x ∈ V, Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) ≤ L)
    (hhg : ∀ x ∈ V, Real.sqrt (g.inner x (gradFun g h x) (gradFun g h x)) ≤ B)
    (hEf : (∫ x, normSq0S g x 2 (hessTensorAt g f x) ∂μ[|V]) ≤ εf ^ 2)
    (hEh : (∫ x, normSq0S g x 2 (hessTensorAt g h x) ∂μ[|V]) ≤ εh ^ 2) :
    (μ S)⁻¹ * (∫⁻ z in V, ENNReal.ofReal (Real.sqrt (normSq0S g z 2 (hessTensorAt g f z)) *
        Real.sqrt (g.inner z (gradFun g h z) (gradFun g h z)) +
        Real.sqrt (normSq0S g z 2 (hessTensorAt g h z)) *
        Real.sqrt (g.inner z (gradFun g f z) (gradFun g f z))) ∂μ) ≤
      D * ENNReal.ofReal (B * εf + L * εh) := by
  have hV0 : μ V ≠ 0 := ne_of_gt ((pos_iff_ne_zero.mpr hS0).trans_le (measure_mono hSV))
  have hVfin : μ V ≠ ⊤ := (measure_mono hVK).trans_lt hK.measure_lt_top |>.ne
  have hb := lintegral_cond_hessian_contraction_le_of_energy g hU hK hKU hVK hV hV0
    hf hh hL hB hεf hεh hfg hhg hEf hEh
  let e := fun z => ENNReal.ofReal (Real.sqrt (normSq0S g z 2 (hessTensorAt g f z)) *
    Real.sqrt (g.inner z (gradFun g h z) (gradFun g h z)) +
    Real.sqrt (normSq0S g z 2 (hessTensorAt g h z)) *
    Real.sqrt (g.inner z (gradFun g f z) (gradFun g f z)))
  have heq : (∫⁻ z in V, e z ∂μ) = μ V * ∫⁻ z, e z ∂μ[|V] := by
    simp only [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
    rw [← mul_assoc, ENNReal.mul_inv_cancel hV0 hVfin, one_mul]
  have hratio : (μ S)⁻¹ * μ V ≤ D := by
    calc
      _ ≤ (μ S)⁻¹ * (D * μ S) := mul_le_mul' le_rfl hmass
      _ = D := by rw [mul_left_comm, ENNReal.inv_mul_cancel hS0 hSfin, mul_one]
  change (μ S)⁻¹ * (∫⁻ z in V, e z ∂μ) ≤ _
  rw [heq, ← mul_assoc]
  exact mul_le_mul' hratio hb
end DifferentialGeometry
