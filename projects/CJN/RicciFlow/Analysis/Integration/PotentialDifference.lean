/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Operator.GradientDifference
import DifferentialGeometry.Geometry.Operator.GradientPairingRegularity
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Actual normalized gradient and scalar-defect transfer under a potential correction. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ProbabilityTheory
namespace RicciFlow.Analysis.Integration
open DifferentialGeometry Geometry.Operator
open RicciFlow.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- Input and error gradient integrability imply output gradient integrability
and the actual normalized energy bound. -/
theorem average_normGradSq_le_input_add_difference (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U)
    (hfi : IntegrableOn (normGradSqFun g f) U μ)
    (hwi : IntegrableOn (normGradSqFun g (fun x => h x - f x)) U μ) :
    IntegrableOn (normGradSqFun g h) U μ ∧
      (∫ x, normGradSqFun g h x ∂μ[|U]) ≤ 2 * (∫ x, normGradSqFun g f x ∂μ[|U]) +
        2 * ∫ x, normGradSqFun g (fun y => h y - f y) x ∂μ[|U] := by
  have hc : ContinuousOn (normGradSqFun g h) U :=
    (contMDiffOn_inner_gradFun g hU hh hh).continuousOn
  have hsum : Integrable (fun x => 2 * normGradSqFun g f x +
      2 * normGradSqFun g (fun y => h y - f y) x) (μ.restrict U) :=
    (hfi.const_mul 2).add (hwi.const_mul 2)
  have hbound := (ae_restrict_mem (μ := μ) hU.measurableSet).mono (fun x hx =>
    normGradSq_le_input_add_difference g
      ((hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      ((hh.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)))
  have hhi : IntegrableOn (normGradSqFun g h) U μ :=
    hsum.mono_nonneg (hc.aestronglyMeasurable hU.measurableSet)
      (Eventually.of_forall (normGradSqFun_nonneg g h)) hbound
  refine ⟨hhi, ?_⟩
  have hb := integral_mono_ae hhi hsum hbound
  rw [integral_add (hfi.const_mul 2) (hwi.const_mul 2), integral_const_mul,
    integral_const_mul] at hb
  have hn := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (show 0 ≤ μ.real U from
    measureReal_nonneg))
  simp only [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  dsimp only [Measure.real] at hn
  convert hn using 1
  ring

/-- The actual output scalar defect is integrable and controlled by the input
defect and two actual correction energies. Gradient bounds are pointwise inputs. -/
theorem average_squaredDistanceDefect_le_input_error (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U)
    {F H : ℝ} (hF : ∀ x ∈ U, normGradSqFun g f x ≤ F)
    (hH : ∀ x ∈ U, normGradSqFun g h x ≤ H)
    (hqi : IntegrableOn (fun x => squaredDistanceDefect g f x ^ 2) U μ)
    (hgi : IntegrableOn (normGradSqFun g (fun x => h x - f x)) U μ)
    (hwi : IntegrableOn (fun x => (h x - f x) ^ 2) U μ) :
    IntegrableOn (fun x => squaredDistanceDefect g h x ^ 2) U μ ∧
      (∫ x, squaredDistanceDefect g h x ^ 2 ∂μ[|U]) ≤
        2 * (∫ x, squaredDistanceDefect g f x ^ 2 ∂μ[|U]) +
        8 * (H + F) * (∫ x, normGradSqFun g (fun y => h y - f y) x ∂μ[|U]) +
        64 * ∫ x, (h x - f x) ^ 2 ∂μ[|U] := by
  have hc : ContinuousOn (fun x => squaredDistanceDefect g h x ^ 2) U := by
    unfold squaredDistanceDefect
    exact ((contMDiffOn_inner_gradFun g hU hh hh).continuousOn.sub
      (hh.continuousOn.const_mul 4)).pow 2
  have hfirst : Integrable (fun x => 2 * squaredDistanceDefect g f x ^ 2 +
      8 * (H + F) * normGradSqFun g (fun y => h y - f y) x) (μ.restrict U) :=
    (hqi.const_mul 2).add (hgi.const_mul (8 * (H + F)))
  have hsum : Integrable (fun x => 2 * squaredDistanceDefect g f x ^ 2 +
      8 * (H + F) * normGradSqFun g (fun y => h y - f y) x +
        64 * (h x - f x) ^ 2) (μ.restrict U) := hfirst.add (hwi.const_mul 64)
  have hbound := (ae_restrict_mem (μ := μ) hU.measurableSet).mono (fun x hx =>
    squaredDistanceDefect_sq_le_of_gradient_bounds g
      ((hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      ((hh.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) (hF x hx) (hH x hx))
  have hhi : IntegrableOn (fun x => squaredDistanceDefect g h x ^ 2) U μ :=
    hsum.mono_nonneg (hc.aestronglyMeasurable hU.measurableSet)
      (Eventually.of_forall (fun x => sq_nonneg _)) hbound
  refine ⟨hhi, ?_⟩
  have hb := integral_mono_ae hhi hsum hbound
  rw [integral_add hfirst (hwi.const_mul 64),
    integral_add (hqi.const_mul 2) (hgi.const_mul (8 * (H + F))),
    integral_const_mul, integral_const_mul, integral_const_mul] at hb
  have hn := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (show 0 ≤ μ.real U from
    measureReal_nonneg))
  simp only [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  dsimp only [Measure.real] at hn
  convert hn using 1
  ring

end RicciFlow.Analysis.Integration
