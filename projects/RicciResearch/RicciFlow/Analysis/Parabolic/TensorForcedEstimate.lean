/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.StrongTensorEvolution
import RicciFlow.Analysis.Parabolic.StrongTensorTrace
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Quantitative maximal regularity for a forced tensor evolution with zero
initial trace. The Duhamel representation is derived from the strong PDE. -/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Spectral
open scoped Manifold ContDiff NNReal

namespace RicciFlow.Analysis.Parabolic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {r s : ℕ} {a T : ℝ}

/-- A strong solution with zero initial trace gains two spatial derivatives
in time L² and one spatial derivative in time L∞, with explicit constants.
The only forcing on the right side is the prescribed external forcing. -/
theorem tensor_strong_zero_initial_estimates
    (hT : 0 < T) (hT1 : T ≤ 1)
    (A2 : ℝ → TensorHs g r s (a + 2) →L[ℝ] TensorHs g r s a)
    (hm2 : AEStronglyMeasurable A2 (timeMeasure T))
    (C2 : ℝ≥0) (hb2 : ∀ᵐ q ∂timeMeasure T, ‖A2 q‖ ≤ (C2 : ℝ))
    (A1 : ℝ → TensorHs g r s (a + 1) →L[ℝ] TensorHs g r s a)
    (hm1 : AEStronglyMeasurable A1 (timeMeasure T))
    (C1 : ℝ≥0) (hb1 : ∀ᵐ q ∂timeMeasure T, ‖A1 q‖ ≤ (C1 : ℝ))
    (hsmall : (C2 : ℝ) * (1 + T) + (C1 : ℝ) * (2 * Real.sqrt T) < 1)
    (u : timeH1 (TensorHs g r s a) T)
    (U : timeL2 (TensorHs g r s (a + 2)) T)
    (F : timeL2 (TensorHs g r s a) T)
    (hinit : timeH1.trace0 _ T u = 0)
    (hlink : timeL2Inclusion (show a ≤ a + 2 by linarith) U = timeH1.toTimeL2 _ T u)
    (heq : (timeH1.timeDeriv _ T u : ℝ → TensorHs g r s a) =ᵐ[timeMeasure T]
      fun q => tensorScaleLaplacian a (U q) + A2 q (U q) +
        A1 q (tensorHsInclusion (show a + 1 ≤ a + 2 by linarith) (U q)) + F q) :
    let c := (C2 : ℝ) * (1 + T) + (C1 : ℝ) * (2 * Real.sqrt T)
    ‖U‖ ≤ ((1 + T) / (1 - c)) * ‖F‖ ∧
      ∀ᵐ q ∂timeMeasure T,
        ‖tensorHsInclusion (show a + 1 ≤ a + 2 by linarith) (U q)‖ ≤
          (Real.sqrt (1 + T) / (1 - c)) * ‖F‖ := by
  let J := tensorHsInclusion (g := g) (r := r) (s := s)
    (show a + 1 ≤ a + 2 by linarith)
  let JL := J.compLpL 2 (timeMeasure T)
  let Op2 := timeOp A2 hm2 C2 hb2
  let Op1 := timeOp A1 hm1 C1 hb1
  let f := Op2 U + Op1 (JL U) + F
  let c := (C2 : ℝ) * (1 + T) + (C1 : ℝ) * (2 * Real.sqrt T)
  have hf : f =ᵐ[timeMeasure T] fun q => A2 q (U q) + A1 q (J (U q)) + F q := by
    filter_upwards [Lp.coeFn_add (Op2 U + Op1 (JL U)) F,
      Lp.coeFn_add (Op2 U) (Op1 (JL U)), timeOp_apply_ae A2 hm2 C2 hb2 U,
      timeOp_apply_ae A1 hm1 C1 hb1 (JL U),
      J.coeFn_compLpL (p := 2) (μ := timeMeasure T) U] with q hsum hsum' htwo hone hinc
    change (Op2 U + Op1 (JL U) + F) q = _
    rw [hsum, Pi.add_apply, hsum', Pi.add_apply, htwo, hone, hinc]
  have heq' : timeH1.timeDeriv _ T u = timeScaleLaplacian a U + f := by
    apply Lp.ext
    filter_upwards [heq, hf, Lp.coeFn_add (timeScaleLaplacian a U) f,
      timeScaleLaplacian_coeFn U] with q hq hfq hsum hlap
    rw [hq, hsum, Pi.add_apply, hlap, hfq]
    abel
  have hc := tensorResolventL2_isCompactOperator g r s
  obtain ⟨hU, _⟩ := strongPair_eq_heatDuhamelEvolution hT hc
    (0 : TensorHs g r s (a + 1)) f u U (by simpa only [map_zero] using hinit) hlink heq'
  have hU' : U = maximalRegularityDuhamelSolutionField a hT
      (0 : TensorHs g r s (a + 2)) f := by
    rw [hU]
    simpa only [map_zero] using heatDuhamelEvolutionField_inclusion hT hc
      (0 : TensorHs g r s (a + 2)) f
  let B := nonautMap a hT (0 : TensorHs g r s (a + 2)) A2 hm2 C2 hb2 A1 hm1 C1 hb1
  have hB0 : B 0 = 0 := by
    dsimp only [B, nonautMap]
    rw [← timeL2Inclusion_maximalRegularityDuhamelSolutionField hT hT1,
      maximalRegularityDuhamelSolutionField_zero_zero hT]
    simp only [map_zero, add_zero]
  have hfB : f = B f + F := by
    change Op2 U + Op1 (JL U) + F = B f + F
    rw [hU']
    dsimp only [B, nonautMap]
    rw [← timeL2Inclusion_maximalRegularityDuhamelSolutionField hT hT1]
    rfl
  have hBn : ‖B f‖ ≤ c * ‖f‖ := by
    have h := nonautMap_dist_le hc hT hT1 (0 : TensorHs g r s (a + 2))
      A2 hm2 C2 hb2 A1 hm1 C1 hb1 f 0
    change dist (B f) (B 0) ≤ c * dist f 0 at h
    simpa only [hB0, dist_zero_right] using h
  have hfn : ‖f‖ ≤ ‖F‖ / (1 - c) := by
    apply (le_div_iff₀ (show 0 < 1 - c by dsimp only [c]; linarith)).mpr
    have hn : ‖f‖ ≤ ‖B f‖ + ‖F‖ := by
      calc
        ‖f‖ = ‖B f + F‖ := congrArg norm hfB
        _ ≤ _ := norm_add_le _ _
    nlinarith
  constructor
  · have hfield := norm_maximalRegularityDuhamelSolutionField_zero_le hT f
    rw [← hU'] at hfield
    calc
      ‖U‖ ≤ (1 + T) * ‖f‖ := hfield
      _ ≤ (1 + T) * (‖F‖ / (1 - c)) :=
        mul_le_mul_of_nonneg_left hfn (by linarith)
      _ = _ := by ring
  · have hfield := maximalRegularityDuhamelSolutionField_inclusion_Ha1_ae_pointwise_le hT f
    rw [← hU'] at hfield
    filter_upwards [hfield, J.coeFn_compLpL (p := 2) (μ := timeMeasure T) U]
      with q hq hinc
    change (timeL2Inclusion _ U) q = J (U q) at hinc
    rw [hinc] at hq
    calc
      ‖J (U q)‖ ≤ Real.sqrt (1 + T) * ‖f‖ := hq
      _ ≤ Real.sqrt (1 + T) * (‖F‖ / (1 - c)) :=
        mul_le_mul_of_nonneg_left hfn (Real.sqrt_nonneg _)
      _ = _ := by ring

/-- The one-derivative estimate holds pointwise on the canonical continuous
trace, through both endpoints, and retains the original strong evolution. -/
theorem exists_bounded_continuous_tensor_forced_trace
    (hT : 0 < T) (hT1 : T ≤ 1)
    (A2 : ℝ → TensorHs g r s (a + 2) →L[ℝ] TensorHs g r s a)
    (hm2 : AEStronglyMeasurable A2 (timeMeasure T))
    (C2 : ℝ≥0) (hb2 : ∀ᵐ q ∂timeMeasure T, ‖A2 q‖ ≤ (C2 : ℝ))
    (A1 : ℝ → TensorHs g r s (a + 1) →L[ℝ] TensorHs g r s a)
    (hm1 : AEStronglyMeasurable A1 (timeMeasure T))
    (C1 : ℝ≥0) (hb1 : ∀ᵐ q ∂timeMeasure T, ‖A1 q‖ ≤ (C1 : ℝ))
    (hsmall : (C2 : ℝ) * (1 + T) + (C1 : ℝ) * (2 * Real.sqrt T) < 1)
    (u : timeH1 (TensorHs g r s a) T)
    (U : timeL2 (TensorHs g r s (a + 2)) T)
    (F : timeL2 (TensorHs g r s a) T)
    (hinit : timeH1.trace0 _ T u = 0)
    (hlink : timeL2Inclusion (show a ≤ a + 2 by linarith) U = timeH1.toTimeL2 _ T u)
    (heq : (timeH1.timeDeriv _ T u : ℝ → TensorHs g r s a) =ᵐ[timeMeasure T]
      fun q => tensorScaleLaplacian a (U q) + A2 q (U q) +
        A1 q (tensorHsInclusion (show a + 1 ≤ a + 2 by linarith) (U q)) + F q) :
    ∃ v : ℝ → TensorHs g r s (a + 1), ContinuousOn v (Icc 0 T) ∧ v 0 = 0 ∧
      (∀ t ∈ Icc 0 T, tensorHsInclusion (show a ≤ a + 1 by linarith) (v t) = u.toFun t) ∧
      ∀ t ∈ Icc 0 T,
        ‖v t‖ ≤ (Real.sqrt (1 + T) /
          (1 - ((C2 : ℝ) * (1 + T) + (C1 : ℝ) * (2 * Real.sqrt T)))) * ‖F‖ := by
  obtain ⟨v, hv, hlinkv, hae⟩ := exists_continuous_strong_tensor_trace hT u U hlink
  have hb := (tensor_strong_zero_initial_estimates hT hT1
    A2 hm2 C2 hb2 A1 hm1 C1 hb1 hsmall u U F hinit hlink heq).2
  let B := (Real.sqrt (1 + T) /
    (1 - ((C2 : ℝ) * (1 + T) + (C1 : ℝ) * (2 * Real.sqrt T)))) * ‖F‖
  have he : (fun t => max ‖v t‖ B) =ᵐ[timeMeasure T] fun _ => B := by
    filter_upwards [hae, hb] with t ht hb
    rw [ht]
    exact max_eq_right hb
  have hall := Measure.eqOn_Icc_of_ae_eq (μ := volume) hT.ne
    he (hv.norm.sup continuousOn_const) continuousOn_const
  refine ⟨v, hv, ?_, hlinkv, fun t ht => max_eq_right_iff.mp (hall ht)⟩
  apply tensorHsInclusion_injective (show a ≤ a + 1 by linarith)
  rw [map_zero, hlinkv 0 ⟨le_rfl, hT.le⟩, timeH1.toFun_zero]
  exact hinit

end RicciFlow.Analysis.Parabolic
