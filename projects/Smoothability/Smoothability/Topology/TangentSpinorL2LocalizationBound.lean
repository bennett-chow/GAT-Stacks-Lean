/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorL2
public import Smoothability.Topology.RiemannianChartDensityBound
public import Smoothability.LinearAlgebra.SpinorEnergyComparison
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Original L2 control of genuine compact coordinate values -/

public section
noncomputable section
open Bundle TauCeti MeasureTheory Set
open scoped Manifold ContDiff Topology ENNReal
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  (s : TangentSpinLift I M)

local instance l2LocalizationAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance l2LocalizationSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance l2LocalizationBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance l2LocalizationVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance l2LocalizationSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance l2LocalizationMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- One constant controls the genuine coordinate values of every original native
L2 section on a compact chart overlap. No derivative or interior-point hypothesis
is needed; the coordinate norm is the original finite-Pi norm. -/
theorem exists_compact_chart_spinorL2_coordinate_bound (a b : M) (K : Set M)
    (hK : IsCompact K) (ha : K ⊆ (trivializationAt F (TangentSpace I) a).baseSet)
    (hb : K ⊆ s.smoothFrameLiftCover.cover b) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : s.SmoothSpinorL2,
      let f := (fun x => (s.spinorConnectionChart b).continuousLinearMapAt ℝ x
        (s.toSpinorSection ψ x)) ∘ (extChartAt I a).symm
      let μ := (Module.finBasis ℝ F).addHaar.restrict ((extChartAt I a) '' K)
      MemLp f 2 μ ∧ (∫ y, ‖f y‖ ^ 2 ∂μ) ≤ C * ‖ψ‖ ^ 2 := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle F (TangentSpace I : M → Type) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨m, _, hm, _, hδ⟩ := exists_compact_chartVolumeDensity_bounds a hK ha
  let C := 1 / m
  have hC : 0 ≤ C := div_nonneg zero_le_one hm.le
  have hCm : C * m = 1 := div_mul_cancel₀ _ hm.ne'
  refine ⟨C, hC, fun ψ => ?_⟩
  let χ := extChartAt I a
  let q := fun x => (s.spinorConnectionChart b).continuousLinearMapAt ℝ x
    (s.toSpinorSection ψ x)
  let f := q ∘ χ.symm
  let μ := (Module.finBasis ℝ F).addHaar.restrict (χ '' K)
  let E := fun x =>
    (s.spinorHermitianFiber x (s.toSpinorSection ψ x) (s.toSpinorSection ψ x)).re
  have hψ := (s.toSpinorSection ψ).contMDiff
  have hE (x : M) : 0 ≤ E x := by
    dsimp only [E]
    by_cases hz : s.toSpinorSection ψ x = 0
    · simp [hz]
    · exact (s.spinorHermitianFiber_pos x _ hz).le
  have hs : K ⊆ (chartAt H a).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using ha
  have hsχ : K ⊆ χ.source := by
    change K ⊆ (extChartAt I a).source
    simpa only [extChartAt_source] using hs
  have himage : IsCompact (χ '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt (I := I) a).mono hsχ)
  have hq (x : M) (hx : x ∈ K) : ContinuousAt q x := by
    let e := s.spinorConnectionChart b
    have hreg : ContMDiffAt I 𝓘(ℝ, S) ∞ q x := by
      apply ((e.contMDiffAt_section_iff (hb hx)).mp (hψ x)).congr_of_eventuallyEq
      filter_upwards [e.open_baseSet.mem_nhds (hb hx)] with y hy
      exact Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hy
        (s.toSpinorSection ψ y)
    exact hreg.continuousAt
  have hc : ContinuousOn f (χ '' K) := by
    rintro _ ⟨x, hx, rfl⟩
    have hq' : ContinuousAt q (χ.symm (χ x)) := by
      rw [χ.left_inv (hsχ hx)]
      exact hq x hx
    exact (hq'.comp (continuousAt_extChartAt_symm' (hsχ hx))).continuousWithinAt
  have hf : MemLp f 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm
      (hc.aestronglyMeasurable himage.isClosed.measurableSet)).mpr
    exact (hc.norm.pow 2).integrableOn_compact himage
  refine ⟨hf, ?_⟩
  have hpoint (x : M) (hx : x ∈ K) :
      ‖q x‖ ^ 2 ≤ C * (chartVolumeDensity (I := I) a x * E x) := by
    have hH : spinorHermitian (q x) (q x) =
        s.spinorHermitianFiber x (s.toSpinorSection ψ x) (s.toSpinorSection ψ x) := by
      dsimp only [q]
      rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
        (s.spinorConnectionChart b) (hb hx)]
      exact s.spinorHermitianFiber_connectionChart b x (hb hx) _ _
    have hnorm := norm_sq_le_spinorHermitian_self (q x)
    rw [hH] at hnorm
    have hscale : 1 ≤ C * chartVolumeDensity (I := I) a x := by
      rw [← hCm]
      exact mul_le_mul_of_nonneg_left (hδ x hx).1 hC
    calc
      _ ≤ E x := hnorm
      _ ≤ _ := by
        simpa only [one_mul, mul_assoc] using
          mul_le_mul_of_nonneg_right hscale (hE x)
  have hchart := setLIntegral_riemannianVolume_of_subset (I := I) hs
    hK.isClosed.measurableSet (fun x => ENNReal.ofReal (E x))
  change (∫⁻ x in K, ENNReal.ofReal (E x) ∂s.metricVolume) =
    ∫⁻ y in χ '' K, ENNReal.ofReal (chartVolumeDensity (I := I) a (χ.symm y)) *
      ENNReal.ofReal (E (χ.symm y)) ∂(Module.finBasis ℝ F).addHaar at hchart
  have hlin : (∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (E x) ∂s.metricVolume := by
    calc
      _ ≤ ∫⁻ y in χ '' K, ENNReal.ofReal C *
          (ENNReal.ofReal (chartVolumeDensity (I := I) a (χ.symm y)) *
            ENNReal.ofReal (E (χ.symm y))) ∂(Module.finBasis ℝ F).addHaar := by
        apply setLIntegral_mono' himage.isClosed.measurableSet
        rintro _ ⟨x, hx, rfl⟩
        change ENNReal.ofReal (‖q (χ.symm (χ x))‖ ^ 2) ≤ _
        rw [χ.left_inv (hsχ hx)]
        calc
          _ ≤ ENNReal.ofReal (C * (chartVolumeDensity (I := I) a x * E x)) :=
            ENNReal.ofReal_le_ofReal (hpoint x hx)
          _ = _ := by
            rw [ENNReal.ofReal_mul hC,
              ENNReal.ofReal_mul (chartVolumeDensity_nonneg a x)]
      _ = ENNReal.ofReal C * ∫⁻ x in K, ENNReal.ofReal (E x) ∂s.metricVolume := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hchart]
      _ ≤ _ := mul_le_mul le_rfl
        (setLIntegral_le_lintegral K (fun x => ENNReal.ofReal (E x))) zero_le zero_le
  have hiH := s.integrable_spinorHermitianFiber _ _ hψ hψ
  have heH : ENNReal.ofReal (∫ x, E x ∂s.metricVolume) =
      ∫⁻ x, ENNReal.ofReal (E x) ∂s.metricVolume :=
    ofReal_integral_eq_lintegral_ofReal hiH.re (Filter.Eventually.of_forall hE)
  have hnorm := s.norm_spinorL2Embedding_sq ψ
  rw [s.spinorL2Embedding.norm_map] at hnorm
  change ‖ψ‖ ^ 2 = ∫ x, E x ∂s.metricVolume at hnorm
  rw [← heH, ← hnorm] at hlin
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have he : ENNReal.ofReal (∫ y, ‖f y‖ ^ 2 ∂μ) =
      ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (sq_nonneg ‖ψ‖))).mp
  rw [he, ENNReal.ofReal_mul hC]
  exact hlin

end Smoothability.TangentSpinLift
