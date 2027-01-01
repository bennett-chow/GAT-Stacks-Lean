/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.RelaxedPerimeter
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
/-!
# Smooth unit-interval approximation of measurable indicators

A compact Hausdorff finite-dimensional smooth manifold has regular finite Borel
measures. Smooth Urysohn separation of a closed inner approximation and a small
open neighborhood gives actual L1 approximation with values in [0,1].
No metric, volume normalization, or heat kernel is required.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory Manifold
open scoped Topology ENNReal ContDiff Manifold
open DifferentialGeometry
namespace DifferentialGeometry
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
/-- A genuine smooth [0,1] approximation with any prescribed positive L1 error. -/
theorem exists_smooth_unit_indicator_eLpNorm_le
    (μ : Measure M) [IsFiniteMeasure μ] {A : Set M} (hA : MeasurableSet A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧
      (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
      eLpNorm (f - A.indicator (fun _ => (1 : ℝ))) 1 μ ≤ ENNReal.ofReal ε := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let : TopologicalSpace.MetrizableSpace M :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable M
  have hδ : ENNReal.ofReal (ε/2) ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  obtain ⟨F,hFA,hF,hAF⟩ := hA.exists_isClosed_sdiff_lt (measure_ne_top μ A) hδ
  obtain ⟨U,hFU,hU,_,hUF⟩ := hF.measurableSet.exists_isOpen_sdiff_lt (measure_ne_top μ F) hδ
  obtain ⟨⟨f,hf⟩,hf0,hf1,hfrange⟩ := exists_contMDiffMap_zero_one_of_isClosed I
    hU.isClosed_compl hF (disjoint_compl_left_iff.mpr hFU) (n := ⊤)
  simp only [ContMDiffMap.coeFn_mk] at hf0 hf1 hfrange
  have hfirst : eLpNorm ((f : M → ℝ) - F.indicator (fun _ => (1 : ℝ))) 1 μ ≤
      μ (U \ F) := by
    have hb (x : M) : ‖f x - F.indicator (fun _ => (1 : ℝ)) x‖ ≤
        ‖(U \ F).indicator (fun _ => (1 : ℝ)) x‖ := by
      by_cases hxF : x ∈ F
      · simp only [hf1 hxF,Pi.one_apply,indicator_of_mem hxF,sub_self,norm_zero,
          norm_nonneg]
      · by_cases hxU : x ∈ U
        · rw [indicator_of_notMem hxF,indicator_of_mem (show x ∈ U \ F from ⟨hxU,hxF⟩),sub_zero,
            Real.norm_eq_abs,abs_of_nonneg (hfrange x).1]
          simpa using (hfrange x).2
        · simp only [hf0 hxU,Pi.zero_apply,indicator_of_notMem hxF,
            indicator_of_notMem (show x ∉ U \ F from fun h => hxU h.1),sub_self,norm_zero,le_refl]
    have h := eLpNorm_mono (μ := μ) (hf.continuous.aestronglyMeasurable.sub
      (aestronglyMeasurable_const.indicator hF.measurableSet)) hb (p := 1)
    simpa only [eLpNorm_indicator_const (hU.measurableSet.diff hF.measurableSet).nullMeasurableSet
      one_ne_zero ENNReal.one_ne_top, ENNReal.toReal_one,div_one,ENNReal.rpow_one,
      enorm_one,one_mul] using h
  have hsecond : eLpNorm (F.indicator (fun _ => (1 : ℝ)) -
      A.indicator (fun _ => (1 : ℝ))) 1 μ ≤ μ (A \ F) := by
    have he : F.indicator (fun _ => (1 : ℝ)) - A.indicator (fun _ => (1 : ℝ)) =
        -(A \ F).indicator (fun _ => (1 : ℝ)) := by
      funext x
      by_cases hxF : x ∈ F
      · simp [hxF,hFA hxF]
      · by_cases hxA : x ∈ A <;> simp [hxF,hxA]
    rw [he,eLpNorm_neg]
    simp only [eLpNorm_indicator_const (hA.diff hF.measurableSet).nullMeasurableSet
      one_ne_zero ENNReal.one_ne_top, ENNReal.toReal_one,div_one,ENNReal.rpow_one,
      enorm_one,one_mul,le_refl]
  refine ⟨f,hf,hfrange,?_⟩
  have he : (f : M → ℝ) - A.indicator (fun _ => (1 : ℝ)) =
      ((f : M → ℝ) - F.indicator (fun _ => (1 : ℝ))) +
        (F.indicator (fun _ => (1 : ℝ)) - A.indicator (fun _ => (1 : ℝ))) := by
    funext x
    simp only [Pi.sub_apply,Pi.add_apply]
    ring
  rw [he]
  calc
    _ ≤ _ := eLpNorm_add_le (le_refl (1 : ℝ≥0∞))
    _ ≤ μ (U \ F) + μ (A \ F) := add_le_add hfirst hsecond
    _ ≤ ENNReal.ofReal (ε/2) + ENNReal.ofReal (ε/2) := add_le_add hUF.le hAF.le
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le]
      congr 1
      ring
end DifferentialGeometry
namespace DifferentialGeometry
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
/-- Every measurable indicator has a smooth unit-interval L1 approximation sequence. -/
theorem exists_smooth_unit_indicator_approximation
    (μ : Measure M) [IsFiniteMeasure μ] {A : Set M} (hA : MeasurableSet A) :
    ∃ h : ℕ → M → ℝ, IsSmoothUnitApproximation I μ A h := by
  choose h hsm hb he using fun n : ℕ =>
    exists_smooth_unit_indicator_eLpNorm_le (I := I) μ hA
      (show (0 : ℝ) < 1 / ((n : ℝ)+1) by positivity)
  refine ⟨h,hsm,hb,?_⟩
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ)+1))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) he
end DifferentialGeometry

