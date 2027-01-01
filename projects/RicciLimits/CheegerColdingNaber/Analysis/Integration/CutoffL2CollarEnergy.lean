/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Integration.IntegratedGluingEnergy
import CheegerColdingNaber.Geometry.Operator.GradientEnergySupport

/-! Interior cutoff energy controlled by actual scalar collar mass. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A smooth cutoff equal to one on the inner open set costs only actual
scalar L2 mass on the outer collar. No uniform bound for the source function
is used, and all required integrability follows from smooth compact supports. -/
theorem integral_normGradSq_cutoff_mul_le_collar_l2
    (g : SmoothRiemannianMetric I M) {u χ : M → ℝ} {U K : Set M}
    (hU : IsOpen U) (hK : IsOpen K)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (huc : HasCompactSupport u)
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (hχc : HasCompactSupport χ)
    (hχ01 : ∀ x ∈ U, χ x ∈ Icc 0 1) (hχK : EqOn χ (fun _ => 1) K)
    {C ε : ℝ} (hε : 0 < ε)
    (hχC : ∀ x ∈ U, normGradSqFun g χ x ≤ C) :
    (∫ x in U, normGradSqFun g (fun y => χ y * u y) x
      ∂riemannianVolumeMeasure I M g) ≤
      (1 + ε) * (∫ x in U, normGradSqFun g u x ∂riemannianVolumeMeasure I M g) +
      (1 + ε⁻¹) * C * ∫ x in U \ K, (u x) ^ 2 ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hEu : IntegrableOn (normGradSqFun g u) U μ :=
    ((normGradSqFun_contMDiff g hu).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_normGradSqFun g huc)).integrableOn
  have hcost : IntegrableOn (fun x => (u x) ^ 2 * normGradSqFun g χ x) U μ :=
    (Continuous.integrable_of_hasCompactSupport
      ((hu.continuous.pow 2).mul (normGradSqFun_contMDiff g hχ).continuous)
      (hasCompactSupport_normGradSqFun g hχc).mul_left).integrableOn
  have hweight : IntegrableOn (fun x => χ x * normGradSqFun g u x) U μ :=
    (Continuous.integrable_of_hasCompactSupport
      (hχ.continuous.mul (normGradSqFun_contMDiff g hu).continuous) hχc.mul_right).integrableOn
  have hweightle : (∫ x in U, χ x * normGradSqFun g u x ∂μ) ≤
      ∫ x in U, normGradSqFun g u x ∂μ := by
    apply integral_mono_ae hweight hEu
    filter_upwards [ae_restrict_mem (μ := μ) hU.measurableSet] with x hx
    exact mul_le_of_le_one_left (normGradSqFun_nonneg g u x) (hχ01 x hx).2
  have hzero (x : M) (hx : x ∈ K) : normGradSqFun g χ x = 0 := by
    have he : χ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
      Filter.mem_of_superset (hK.mem_nhds hx) fun y hy => hχK hy
    have hg : gradFun g χ x = 0 := by
      apply gradFun_eq_zero_of_mfderiv_eq_zero g χ
      rw [he.mfderiv_eq, mfderiv_const]
      rfl
    rw [normGradSqFun_def, hg, map_zero]
  have hucsq : HasCompactSupport (fun x => (u x) ^ 2) := by
    simpa only [pow_two, Pi.mul_apply] using! huc.mul_right (f' := u)
  have husq : Integrable (fun x => (u x) ^ 2) μ :=
    (hu.continuous.pow 2).integrable_of_hasCompactSupport hucsq
  have hcollar : (∫ x in U, (u x) ^ 2 * normGradSqFun g χ x ∂μ) ≤
      C * ∫ x in U \ K, (u x) ^ 2 ∂μ := by
    have hI : Integrable (Kᶜ.indicator (fun x => C * (u x) ^ 2)) (μ.restrict U) :=
      ((husq.const_mul C).integrableOn).indicator hK.measurableSet.compl
    have hb := integral_mono_ae hcost hI (by
      filter_upwards [ae_restrict_mem (μ := μ) hU.measurableSet] with x hx
      by_cases hxK : x ∈ K
      · rw [indicator_of_notMem (show x ∉ Kᶜ from fun h => h hxK), hzero x hxK, mul_zero]
      · rw [indicator_of_mem (show x ∈ Kᶜ from hxK)]
        exact (mul_le_mul_of_nonneg_left (hχC x hx) (sq_nonneg _)).trans_eq (mul_comm _ _))
    rw [integral_indicator hK.measurableSet.compl,
      Measure.restrict_restrict hK.measurableSet.compl, inter_comm, ← Set.sdiff_eq,
      integral_const_mul] at hb
    exact hb
  have hz : normGradSqFun g (fun _ : M => (0 : ℝ)) = fun _ => 0 := by
    funext x
    rw [normGradSqFun_def, Geometry.Operator.gradFun_const, map_zero]
  have hb := integral_normGradSq_cutoff_mix_le g (h := fun _ => 0) hU
    hu.contMDiffOn contMDiffOn_const
    hχ.contMDiffOn hχ01 hEu (by simpa only [hz] using integrableOn_zero)
    (by simpa only [sub_zero] using hcost) hε
  simp only [sub_zero, zero_add, hz, mul_zero, integral_zero, add_zero] at hb
  exact hb.2.trans ((add_le_add
    (mul_le_mul_of_nonneg_left hweightle (by positivity : 0 ≤ 1 + ε))
    (mul_le_mul_of_nonneg_left hcollar (by positivity : 0 ≤ 1 + ε⁻¹))).trans_eq (by ring))
end DifferentialGeometry
