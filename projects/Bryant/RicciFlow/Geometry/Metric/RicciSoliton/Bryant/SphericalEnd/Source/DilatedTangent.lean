/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundTangentDistanceScale

/-! # Every fixed dilation of a tangent is an actual tangent of the same original pole -/
noncomputable section
open Set Filter Function MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped NNReal ENNReal Topology
namespace BryantBlueprint.SphericalEnd
universe u

private theorem dilatedPast_times (a : ℝ≥0) [NeZero a] :
    parabolicTimes (Iic (0 : ℝ)) a 0 = Iic 0 := by rw [parabolicTimes_Iic,mul_zero,zero_add]

/-- A parabolic dilation at zero expressed on the original closed past half-line. -/
def dilatedPast (V : MetricFlowPair.{u} (Iic (0 : ℝ))) (a : ℝ≥0) [NeZero a] :
    MetricFlowPair.{u} (Iic (0 : ℝ)) := (dilatedPast_times a) ▸ V.parabolicRescale a 0

private theorem cast_pair_isometry {I J : Set ℝ} (W : MetricFlowPair.{u} I) (h : I = J) :
    Nonempty (W.AEIsometry (h ▸ W : MetricFlowPair.{u} J)) := by
  cases h
  exact ⟨AEIsometry.refl W⟩

/-- The time-domain identification preserves the full rescaled measured flow. -/
theorem dilatedPast_isometry (V : MetricFlowPair.{u} (Iic (0 : ℝ))) (a : ℝ≥0) [NeZero a] :
    Nonempty ((V.parabolicRescale a 0).AEIsometry (dilatedPast V a)) :=
  cast_pair_isometry _ _

private theorem cast_singleton {I J : Set ℝ} (W : MetricFlowPair.{u} I) (h : I = J)
    (hs : W.HasSingletonSlice 0) : (h ▸ W : MetricFlowPair.{u} J).HasSingletonSlice 0 := by
  cases h
  exact hs

/-- The rescaled pointed model is still based at its singleton terminal slice. -/
theorem dilatedPast_singleton {V : MetricFlowPair.{u} (Iic (0 : ℝ))} (a : ℝ≥0) [NeZero a]
    (hs : V.HasSingletonSlice 0) : (dilatedPast V a).HasSingletonSlice 0 := by
  apply cast_singleton
  simpa only [mul_zero,zero_add] using (V.hasSingletonSlice_parabolicRescale_iff a 0 0).mpr hs

variable {I : Set ℝ} (F : MetricFlow.{u} I) (t : I) (x : F.Slice t) (hI : Iic (t : ℝ) ⊆ I)

include hI in
/-- A fixed dilation of the limiting geometry is realized by multiplying the very
same sequence of original physical length scales by that constant. -/
theorem tangentAlong_dilatedPast {c : ℕ → ℝ≥0} [∀ n, NeZero (c n)]
    {V : MetricFlowPair.{u} (Iic (0 : ℝ))} (h : F.IsTangentFlowAlong t x V c)
    (a : ℝ≥0) [NeZero a] : F.IsTangentFlowAlong t x (dilatedPast V a) (fun n => a*c n) := by
  obtain ⟨e⟩ := dilatedPast_isometry V a
  refine ⟨dilatedPast_singleton a h.1,fun T hT => ?_,fun T _ => ?_⟩
  · have ht := ENNReal.Tendsto.const_mul
      (h.2.1 (T/(a:ℝ)^2) (div_pos hT (sq_scale_pos (c := a))))
      (Or.inr (ENNReal.coe_ne_top (r := a)))
    simpa only [mul_zero,← tangentDistance_mul_of_rescaled_isometry F t x hI _ a e] using ht
  · have he (n : ℕ) : tangentWindow I t (a*c n) T = Icc (-T) 0 :=
      tangentWindow_eq_Icc (fun _ ht => hI ht.2)
    simpa only [he,sdiff_self,measure_empty] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))

end BryantBlueprint.SphericalEnd
