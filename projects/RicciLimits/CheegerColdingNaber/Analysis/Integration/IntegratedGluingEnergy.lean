/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Operator.GradientGluingEnergy
import CheegerColdingNaber.Geometry.Metric.GradientGramDerivative
import DifferentialGeometry.Analysis.Integration.Measure.LocalRestriction
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Integrated scalar gluing energy with its actual mismatch cost. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Local smooth interpolation has finite energy and the sharp convex energy
bound, with an explicit square-mismatch term. No global smooth extension is
needed and integrability of the interpolated energy is a conclusion. -/
theorem integral_normGradSq_cutoff_mix_le
    (g : SmoothRiemannianMetric I M) {f h χ : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U)
    (hχ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ U)
    (hχ01 : ∀ x ∈ U, χ x ∈ Icc 0 1)
    (hEf : IntegrableOn (normGradSqFun g f) U (riemannianVolumeMeasure I M g))
    (hEh : IntegrableOn (normGradSqFun g h) U (riemannianVolumeMeasure I M g))
    (hcost : IntegrableOn (fun x => (f x - h x) ^ 2 * normGradSqFun g χ x)
      U (riemannianVolumeMeasure I M g)) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (normGradSqFun g (fun y => h y + χ y * (f y - h y)))
      U (riemannianVolumeMeasure I M g) ∧
    (∫ x in U, normGradSqFun g (fun y => h y + χ y * (f y - h y)) x
      ∂riemannianVolumeMeasure I M g) ≤
      (1 + ε) * ((∫ x in U, χ x * normGradSqFun g f x ∂riemannianVolumeMeasure I M g) +
        ∫ x in U, (1 - χ x) * normGradSqFun g h x ∂riemannianVolumeMeasure I M g) +
      (1 + ε⁻¹) * ∫ x in U, (f x - h x) ^ 2 * normGradSqFun g χ x
        ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  have hfc : ContinuousOn (normGradSqFun g f) U :=
    (contMDiffOn_inner_gradFun g hU hf hf).continuousOn
  have hhc : ContinuousOn (normGradSqFun g h) U :=
    (contMDiffOn_inner_gradFun g hU hh hh).continuousOn
  have hfi : IntegrableOn (fun x => χ x * normGradSqFun g f x) U μ := by
    apply hEf.mono_nonneg
      ((hχ.continuousOn.mul hfc).aestronglyMeasurable hU.measurableSet)
    · filter_upwards [ae_restrict_mem (μ := μ) hU.measurableSet] with x hx
      exact mul_nonneg (hχ01 x hx).1 (normGradSqFun_nonneg g f x)
    · filter_upwards [ae_restrict_mem (μ := μ) hU.measurableSet] with x hx
      exact mul_le_of_le_one_left (normGradSqFun_nonneg g f x) (hχ01 x hx).2
  have hhi : IntegrableOn (fun x => (1 - χ x) * normGradSqFun g h x) U μ := by
    apply hEh.mono_nonneg
      (((continuousOn_const.sub hχ.continuousOn).mul hhc).aestronglyMeasurable hU.measurableSet)
    · filter_upwards [ae_restrict_mem (μ := μ) hU.measurableSet] with x hx
      exact mul_nonneg (sub_nonneg.mpr (hχ01 x hx).2) (normGradSqFun_nonneg g h x)
    · filter_upwards [ae_restrict_mem (μ := μ) hU.measurableSet] with x hx
      apply mul_le_of_le_one_left (normGradSqFun_nonneg g h x)
      change 1 - χ x ≤ 1
      linarith [(hχ01 x hx).1]
  have hmix := hh.add (hχ.mul (hf.sub hh))
  have hmc : ContinuousOn (normGradSqFun g (fun y => h y + χ y * (f y - h y))) U :=
    (contMDiffOn_inner_gradFun g hU hmix hmix).continuousOn
  have hdom := ((hfi.add hhi).const_mul (1 + ε)).add (hcost.const_mul (1 + ε⁻¹))
  have hle : ∀ᵐ x ∂μ.restrict U,
      normGradSqFun g (fun y => h y + χ y * (f y - h y)) x ≤
      (1 + ε) * (χ x * normGradSqFun g f x + (1 - χ x) * normGradSqFun g h x) +
        (1 + ε⁻¹) * ((f x - h x) ^ 2 * normGradSqFun g χ x) := by
    filter_upwards [ae_restrict_mem (μ := μ) hU.measurableSet] with x hx
    have H := normGradSq_cutoff_mix_le g
      ((hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      ((hh.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      ((hχ.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) (hχ01 x hx) hε
    simpa only [mul_assoc] using H
  have hmi := hdom.mono_nonneg (hmc.aestronglyMeasurable hU.measurableSet)
    (Eventually.of_forall (normGradSqFun_nonneg g _)) hle
  refine ⟨hmi, ?_⟩
  have H := integral_mono_ae hmi hdom hle
  have hsplit := integral_add ((hfi.add hhi).const_mul (1 + ε)) (hcost.const_mul (1 + ε⁻¹))
  have hinside := integral_add hfi hhi
  simp only [Pi.add_apply] at H hsplit hinside
  rw [hsplit, integral_const_mul, integral_const_mul, hinside] at H
  exact H
end DifferentialGeometry
