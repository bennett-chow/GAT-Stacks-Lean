/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Calculus.TwoNormalCutoff
import HarmonicMaps.MeasureTheory.IntegralCauchySchwarz
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import DifferentialGeometry.Analysis.Integration.Measure.EuclideanCoordinates
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Two-normal tube volume and vanishing L2 cutoff flux

Exact quadratic tube volume, bounded derivative energy and shrinking L2 mass
give vanishing flux. Compact Euclidean test support supplies the finite tail
restriction under the actual measure-preserving chart.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace F]

local notation "π₁" => ContinuousLinearMap.fst ℝ ℝ (ℝ × F)
local notation "π₂" =>
  (ContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℝ F)
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × F)))

omit [MeasurableSpace F] in
private theorem twoNormalTube_prod (a b ε : ℝ) :
    twoNormalTube π₁ π₂ a b ε =
      Icc (a - 2 * ε) (a + 2 * ε) ×ˢ
        (Icc (b - 2 * ε) (b + 2 * ε) ×ˢ (univ : Set F)) := by
  ext x
  change (|x.1 - a| ≤ 2 * ε ∧ |x.2.1 - b| ≤ 2 * ε) ↔ _
  simp only [mem_prod, mem_Icc, mem_univ, and_true, abs_le]
  constructor
  · rintro ⟨⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩
    constructor <;> constructor <;> linarith
  · rintro ⟨⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩
    constructor <;> constructor <;> linarith

/-- Exact measure of the genuine square tube. -/
theorem measure_twoNormalTube_prod (ν : Measure F) [SFinite ν] (a b ε : ℝ) :
    (volume.prod (volume.prod ν))
        (twoNormalTube π₁ π₂ a b ε) =
      ENNReal.ofReal (4 * ε) * (ENNReal.ofReal (4 * ε) * ν univ) := by
  simp only [twoNormalTube_prod, Measure.prod_prod, Real.volume_Icc]
  rw [show a + 2 * ε - (a - 2 * ε) = 4 * ε by ring,
    show b + 2 * ε - (b - 2 * ε) = 4 * ε by ring]

/-- Exact real tube volume, retaining the actual tail measure. -/
theorem measureReal_twoNormalTube_prod (ν : Measure F) [SFinite ν]
    (a b : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (volume.prod (volume.prod ν)).real
        (twoNormalTube π₁ π₂ a b ε) =
      16 * ε ^ 2 * ν.real univ := by
  simp only [twoNormalTube_prod, measureReal_prod_prod, Real.volume_real_Icc]
  rw [show a + 2 * ε - (a - 2 * ε) = 4 * ε by ring,
    show b + 2 * ε - (b - 2 * ε) = 4 * ε by ring,
    max_eq_left (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hε)]
  ring

/-- Actual tube measures tend to zero, including the codimension-two case. -/
theorem tendsto_measure_twoNormalTube_prod (ν : Measure F) [IsFiniteMeasure ν]
    (a b : ℝ) :
    Tendsto (fun ε : ℝ => (volume.prod (volume.prod ν))
      (twoNormalTube π₁ π₂ a b ε))
      (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun ε : ℝ => ENNReal.ofReal (4 * ε)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ => 4 * ε) := continuous_const.mul continuous_id
    simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using
      ((ENNReal.continuous_ofReal.comp hc).tendsto 0).mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have htail := ENNReal.Tendsto.mul_const h (Or.inr (measure_ne_top ν univ))
  have hprod := ENNReal.Tendsto.mul h (Or.inr (by simp)) htail (Or.inr (by simp))
  simpa only [measure_twoNormalTube_prod, zero_mul] using hprod

/-- The actual L² mass in the shrinking tube vanishes, without any boundedness
assumption on the function. -/
theorem _root_.MeasureTheory.MemLp.tendsto_integral_sq_twoNormalTube_prod
    (ν : Measure F) [IsFiniteMeasure ν] {f : ℝ × (ℝ × F) → ℝ}
    (hf : MemLp f 2 (volume.prod (volume.prod ν))) (a b : ℝ) :
    Tendsto (fun ε : ℝ => ∫ x in
      twoNormalTube π₁ π₂ a b ε,
      f x ^ 2 ∂(volume.prod (volume.prod ν))) (𝓝[>] 0) (𝓝 0) := by
  exact hf.integrable_sq.tendsto_setIntegral_nhds_zero
    (tendsto_measure_twoNormalTube_prod ν a b)

variable [BorelSpace F] [SecondCountableTopology F]

/-- The literal cutoff derivative has a uniformly bounded L² energy. The
constant is derived from the fixed smooth bump and the actual tail volume. -/
theorem exists_twoNormalCutoff_integral_sq_fderiv_bound
    (ν : Measure F) [IsFiniteMeasure ν] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a b ε : ℝ, 0 < ε → ∀ v : ℝ × (ℝ × F),
      (MemLp (fun x => fderiv ℝ
          (twoNormalCutoff π₁ π₂ a b ε) x v)
        2 ((volume.prod (volume.prod ν)).restrict
          (twoNormalTube π₁ π₂ a b ε))) ∧
      (∫ x in twoNormalTube π₁ π₂ a b ε,
        (fderiv ℝ (twoNormalCutoff π₁ π₂ a b ε) x v) ^ 2
          ∂(volume.prod (volume.prod ν))) ≤
        16 * B ^ 2 * (|v.1| + |v.2.1|) ^ 2 * ν.real univ := by
  obtain ⟨B, hB0, hB⟩ := exists_twoNormalCutoff_deriv_bound (E := ℝ × (ℝ × F))
  refine ⟨B, hB0, ?_⟩
  intro a b ε hε v
  let μ : Measure (ℝ × (ℝ × F)) := volume.prod (volume.prod ν)
  let T := twoNormalTube π₁ π₂ a b ε
  let g := fun x => fderiv ℝ
    (twoNormalCutoff π₁ π₂ a b ε) x v
  have hTf : μ T ≠ (⊤ : ℝ≥0∞) := by
    rw [show μ T = ENNReal.ofReal (4 * ε) *
      (ENNReal.ofReal (4 * ε) * ν univ) from measure_twoNormalTube_prod ν a b ε]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν univ))
  have : IsFiniteMeasure (μ.restrict T) := isFiniteMeasure_restrict.mpr hTf
  have hgc : Continuous g :=
    ((contDiff_twoNormalCutoff π₁ π₂ a b ε).continuous_fderiv
      (by simp)).clm_apply continuous_const
  have hgb (x : ℝ × (ℝ × F)) : |g x| ≤ (B / ε) * (|v.1| + |v.2.1|) := by
    exact hB π₁ π₂ a b ε hε x v
  have hgm : MemLp g 2 (μ.restrict T) := MemLp.of_bound
    hgc.aestronglyMeasurable _ (Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using hgb x)
  refine ⟨hgm, ?_⟩
  calc
    (∫ x in T, (g x) ^ 2 ∂μ) ≤
        ∫ _x in T, ((B / ε) * (|v.1| + |v.2.1|)) ^ 2 ∂μ := by
      apply integral_mono hgm.integrable_sq (integrable_const _)
      intro x
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (g x)) (hgb x) 2
    _ = (16 * ε ^ 2 * ν.real univ) *
        ((B / ε) * (|v.1| + |v.2.1|)) ^ 2 := by
      rw [setIntegral_const, smul_eq_mul]
      congr 1
      exact measureReal_twoNormalTube_prod ν a b hε.le
    _ = 16 * B ^ 2 * (|v.1| + |v.2.1|) ^ 2 * ν.real univ := by
      have he : ε * (B / ε) = B := by
        exact mul_div_cancel₀ B hε.ne'
      calc
        _ = 16 * (ε * (B / ε)) ^ 2 * (|v.1| + |v.2.1|) ^ 2 * ν.real univ := by ring
        _ = _ := by rw [he]

/-- Actual codimension-two cutoff cancellation for an arbitrary L² function.
This is the boundary-layer term in weak removal, not an assumed trace or an
assumed cutoff estimate. -/
theorem _root_.MeasureTheory.MemLp.tendsto_integral_mul_twoNormalCutoff_fderiv
    (ν : Measure F) [IsFiniteMeasure ν] {f : ℝ × (ℝ × F) → ℝ}
    (hf : MemLp f 2 (volume.prod (volume.prod ν))) (a b : ℝ) (v : ℝ × (ℝ × F)) :
    Tendsto (fun ε : ℝ => ∫ x, f x * fderiv ℝ
      (twoNormalCutoff π₁ π₂ a b ε) x v
        ∂(volume.prod (volume.prod ν))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B, _hB0, hB⟩ := exists_twoNormalCutoff_integral_sq_fderiv_bound ν
  let μ : Measure (ℝ × (ℝ × F)) := volume.prod (volume.prod ν)
  let C : ℝ := 16 * B ^ 2 * (|v.1| + |v.2.1|) ^ 2 * ν.real univ
  let J (ε : ℝ) := ∫ x, f x * fderiv ℝ
    (twoNormalCutoff π₁ π₂ a b ε) x v ∂μ
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0, J ε ^ 2 ≤
      (∫ x in twoNormalTube π₁ π₂ a b ε,
        f x ^ 2 ∂μ) * C := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have heq : (∫ x in twoNormalTube π₁ π₂ a b ε,
        f x * fderiv ℝ (twoNormalCutoff π₁ π₂ a b ε) x v ∂μ) =
        J ε := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [fderiv_twoNormalCutoff_eq_zero π₁ π₂ a b hε hx v, mul_zero]
    rw [← heq]
    exact (sq_integral_mul_le (hf.restrict _) (hB a b ε hε v).1).trans
      (mul_le_mul_of_nonneg_left (hB a b ε hε v).2
        (integral_nonneg fun x => sq_nonneg (f x)))
  have hmass := hf.tendsto_integral_sq_twoNormalTube_prod ν a b
  have hsq : Tendsto (fun ε => J ε ^ 2) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun ε => sq_nonneg (J ε)) hbound
      (by simpa only [zero_mul] using hmass.mul_const C)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.norm_eq_abs]
    using (Real.continuous_sqrt.tendsto 0).comp hsq

end DifferentialGeometry.Analysis
end

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ContDiff

namespace DifferentialGeometry.Analysis

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 2))
local notation "F" => EuclideanSpace ℝ (Fin d)
local notation "π₁" => ContinuousLinearMap.fst ℝ ℝ (ℝ × F)
local notation "π₂" =>
  (ContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℝ F)
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × F)))

private theorem tendsto_integral_mul_twoNormalCutoff_fderiv_of_tail_support
    (e : E ≃L[ℝ] ℝ × (ℝ × F))
    (he : MeasurePreserving e volume (volume.prod (volume.prod volume)))
    {f : E → ℝ} (hf : MemLp f 2 volume) {B : Set F}
    [IsFiniteMeasure ((volume : Measure F).restrict B)]
    (hs : Function.support f ⊆ e ⁻¹' (univ ×ˢ (univ ×ˢ B)))
    (a b : ℝ) (v : E) :
    Tendsto (fun ε : ℝ => ∫ x, f x * fderiv ℝ
      (twoNormalCutoff (ContinuousLinearMap.comp π₁ e.toContinuousLinearMap)
        (ContinuousLinearMap.comp π₂ e.toContinuousLinearMap) a b ε) x v) (𝓝[>] 0) (𝓝 0) := by
  let μ : Measure (ℝ × (ℝ × F)) := volume.prod (volume.prod volume)
  let ν : Measure F := volume.restrict B
  let S : Set (ℝ × (ℝ × F)) := univ ×ˢ (univ ×ˢ B)
  have hμ : volume.prod (volume.prod ν) = μ.restrict S := by
    dsimp only [μ, ν, S]
    rw [← Measure.prod_restrict, Measure.restrict_univ,
      ← Measure.prod_restrict, Measure.restrict_univ]
  have hback : MeasurePreserving e.symm μ volume :=
    MeasurePreserving.symm e.toHomeomorph.toMeasurableEquiv he
  have hfp : MemLp (fun p => f (e.symm p)) 2 (volume.prod (volume.prod ν)) := by
    rw [hμ]
    simpa only [Function.comp_def] using (hf.comp_measurePreserving hback).restrict S
  have hlim := hfp.tendsto_integral_mul_twoNormalCutoff_fderiv ν a b (e v)
  have heq (ε : ℝ) :
      (∫ p, f (e.symm p) * fderiv ℝ (twoNormalCutoff π₁ π₂ a b ε) p (e v)
        ∂(volume.prod (volume.prod ν))) =
      ∫ x, f x * fderiv ℝ
        (twoNormalCutoff (ContinuousLinearMap.comp π₁ e.toContinuousLinearMap)
          (ContinuousLinearMap.comp π₂ e.toContinuousLinearMap) a b ε) x v := by
    rw [hμ]
    have hwhole :
        (∫ p in S, f (e.symm p) * fderiv ℝ (twoNormalCutoff π₁ π₂ a b ε) p (e v) ∂μ) =
        ∫ p, f (e.symm p) * fderiv ℝ (twoNormalCutoff π₁ π₂ a b ε) p (e v) ∂μ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro p hp
      have hfzero : f (e.symm p) = 0 := by
        by_contra hn
        have hm := hs hn
        exact hp (by simpa only [mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hm)
      rw [hfzero, zero_mul]
    rw [hwhole]
    have hchange := he.integral_comp e.toHomeomorph.measurableEmbedding
      (fun p => f (e.symm p) * fderiv ℝ (twoNormalCutoff π₁ π₂ a b ε) p (e v))
    calc
      _ = ∫ x, f x * fderiv ℝ (twoNormalCutoff π₁ π₂ a b ε) (e x) (e v) := by
        simpa only [ContinuousLinearEquiv.symm_apply_apply] using hchange.symm
      _ = _ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => congrArg (fun z => f x * z)
          (fderiv_twoNormalCutoff_comp e.toContinuousLinearMap π₁ π₂ a b ε x v).symm
  exact hlim.congr' (Eventually.of_forall heq)

/-- Actual Euclidean cutoff cancellation near a codimension-two affine plane.
The compact support controls the otherwise infinite tail volume. The values
and directional derivative are those of the supplied function and chart. -/
theorem _root_.MeasureTheory.MemLp.tendsto_integral_mul_twoNormalCutoff_fderiv_euclidean
    (e : E ≃L[ℝ] ℝ × (ℝ × F))
    (he : MeasurePreserving e volume (volume.prod (volume.prod volume)))
    {f : E → ℝ} (hf : MemLp f 2 volume) (hfc : HasCompactSupport f)
    (a b : ℝ) (v : E) :
    Tendsto (fun ε : ℝ => ∫ x, f x * fderiv ℝ
      (twoNormalCutoff (ContinuousLinearMap.comp π₁ e.toContinuousLinearMap)
        (ContinuousLinearMap.comp π₂ e.toContinuousLinearMap) a b ε) x v) (𝓝[>] 0) (𝓝 0) := by
  have hK : IsCompact ((fun x : E => (e x).2.2) '' tsupport f) :=
    hfc.image (e.continuous.snd.snd)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : F)
  have : IsFiniteMeasure ((volume : Measure F).restrict (closedBall (0 : F) R)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : F) R).measure_lt_top.ne
  apply tendsto_integral_mul_twoNormalCutoff_fderiv_of_tail_support e he hf
    (B := closedBall (0 : F) R) _ a b v
  intro x hx
  exact ⟨mem_univ _, mem_univ _, hR (mem_image_of_mem _ (subset_tsupport f hx))⟩

end DifferentialGeometry.Analysis
end
