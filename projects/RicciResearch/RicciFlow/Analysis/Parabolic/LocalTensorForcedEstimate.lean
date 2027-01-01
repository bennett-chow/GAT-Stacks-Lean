/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.CoefficientBounds
import RicciFlow.Analysis.Parabolic.TensorForcedEstimate

/-! Local quantitative estimates derived from continuous coefficients.
The time interval and bounds are chosen before the solution and forcing. -/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open scoped Manifold ContDiff NNReal

namespace RicciFlow.Analysis.Parabolic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- Continuous parabolic coefficients with vanishing initial principal
perturbation give uniform local estimates for every zero-initial strong
solution and every external forcing. No smallness hypothesis is supplied. -/
theorem exists_local_tensor_forced_estimates
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ)
    {b : ℝ} (hb : 0 < b)
    (A2 : ℝ → TensorHs g r s (a + 2) →L[ℝ] TensorHs g r s a)
    (A1 : ℝ → TensorHs g r s (a + 1) →L[ℝ] TensorHs g r s a)
    (hA2 : ContinuousOn A2 (Icc 0 b)) (hA1 : ContinuousOn A1 (Icc 0 b))
    (hA20 : A2 0 = 0) :
    ∃ T : ℝ, 0 < T ∧ T ≤ b ∧ T ≤ 1 ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ (u : timeH1 (TensorHs g r s a) T)
        (U : timeL2 (TensorHs g r s (a + 2)) T)
        (F : timeL2 (TensorHs g r s a) T),
        timeH1.trace0 _ T u = 0 →
        timeL2Inclusion (show a ≤ a + 2 by linarith) U = timeH1.toTimeL2 _ T u →
        ((timeH1.timeDeriv _ T u : ℝ → TensorHs g r s a) =ᵐ[timeMeasure T]
          fun q => tensorScaleLaplacian a (U q) + A2 q (U q) +
            A1 q (tensorHsInclusion (show a + 1 ≤ a + 2 by linarith) (U q)) + F q) →
        ‖U‖ ≤ B * ‖F‖ ∧
          ∃ v : ℝ → TensorHs g r s (a + 1), ContinuousOn v (Icc 0 T) ∧ v 0 = 0 ∧
            (∀ q ∈ Icc 0 T, tensorHsInclusion (show a ≤ a + 1 by linarith) (v q) =
              u.toFun q) ∧ ∀ q ∈ Icc 0 T, ‖v q‖ ≤ B * ‖F‖ := by
  obtain ⟨T, hT, hTb, hT1, C2, C1, h2, h1, hsmall⟩ :=
    exists_small_time_parabolic_coefficient_bounds hb A2 A1 hA2 hA1 hA20
  have hsub : Icc (0 : ℝ) T ⊆ Icc 0 b := fun _ h => ⟨h.1, h.2.trans hTb⟩
  have hm2 : AEStronglyMeasurable A2 (timeMeasure T) :=
    (hA2.mono hsub).aestronglyMeasurable measurableSet_Icc
  have hm1 : AEStronglyMeasurable A1 (timeMeasure T) :=
    (hA1.mono hsub).aestronglyMeasurable measurableSet_Icc
  have hb2 : ∀ᵐ q ∂timeMeasure T, ‖A2 q‖ ≤ (C2 : ℝ) :=
    (ae_restrict_mem measurableSet_Icc).mono (fun q hq => h2 q hq)
  have hb1 : ∀ᵐ q ∂timeMeasure T, ‖A1 q‖ ≤ (C1 : ℝ) :=
    (ae_restrict_mem measurableSet_Icc).mono (fun q hq => h1 q hq)
  let c := (C2 : ℝ) * (1 + T) + (C1 : ℝ) * (2 * Real.sqrt T)
  let B2 := (1 + T) / (1 - c)
  let B1 := Real.sqrt (1 + T) / (1 - c)
  refine ⟨T, hT, hTb, hT1, max B2 B1, ?_, ?_⟩
  · exact (div_nonneg (by linarith : 0 ≤ 1 + T)
      (sub_nonneg.mpr hsmall.le)).trans (le_max_left _ _)
  · intro u U F hinit hlink heq
    have hU := (tensor_strong_zero_initial_estimates hT hT1 A2 hm2 C2 hb2
      A1 hm1 C1 hb1 hsmall u U F hinit hlink heq).1
    obtain ⟨v, hv, hv0, hvlink, hvbound⟩ := exists_bounded_continuous_tensor_forced_trace
      hT hT1 A2 hm2 C2 hb2 A1 hm1 C1 hb1 hsmall u U F hinit hlink heq
    refine ⟨hU.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg F)),
      v, hv, hv0, hvlink, fun q hq => ?_⟩
    exact (hvbound q hq).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg F))

end RicciFlow.Analysis.Parabolic
