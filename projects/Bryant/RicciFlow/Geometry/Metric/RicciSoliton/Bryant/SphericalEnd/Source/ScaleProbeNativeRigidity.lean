/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeClassifiedRigidity

/-! # Native tangent-at-infinity version of the two-window separation theorem -/
open Set Filter Real MeasureTheory Bamler MetricFlow
open scoped NNReal ENNReal Topology
namespace BryantBlueprint.SphericalEnd
noncomputable section
universe u v

private def inverseParameter (l : ℝ≥0) [NeZero l] : Ioi (0 : ℝ) :=
  ⟨(l : ℝ)⁻¹, inv_pos.mpr (NNReal.coe_pos.mpr (pos_of_ne_zero (NeZero.ne l)))⟩

private theorem reciprocal_inverseParameter (l : ℝ≥0) [NeZero l] :
    reciprocalBlowdownScale (inverseParameter l) = l := NNReal.eq (inv_inv _)

private theorem inverseParameter_tendsto (l : ℕ → ℝ≥0) [∀ n, NeZero (l n)]
    (hl : Tendsto (fun n => (l n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => (inverseParameter (l n) : ℝ)) atTop atTop :=
  tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hl, Eventually.of_forall
    (fun n => NNReal.coe_pos.mpr (pos_of_ne_zero (NeZero.ne (l n))))⟩)

/-- The reciprocal parameterization uses exactly the original positive
length multipliers in the native tangent definition. -/
theorem exists_reciprocalScale_of_tangentAtInfinity
    {I : Set ℝ} {F : MetricFlow.{u} I} {t : I} {p : F.Slice t}
    {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (h : F.IsTangentFlowAtInfinity t p Q) :
    ∃ s : ℕ → Ioi (0 : ℝ), Tendsto (fun n => (s n : ℝ)) atTop atTop ∧
      F.IsTangentFlowAlong t p Q (fun n => reciprocalBlowdownScale (s n)) := by
  obtain ⟨l, hl, hlim, hq⟩ := h
  let : ∀ n, NeZero (l n) := hl
  refine ⟨fun n => inverseParameter (l n), inverseParameter_tendsto l hlim, ?_⟩
  simpa only [reciprocal_inverseParameter] using hq

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {F : MetricFlow.{u} (Iio (0 : ℝ))} (e : SliceCoordinates X F)
  (hd : ∀ s x y, edist (e s x) (e s y) = edist x y)
  (t : Iio (0 : ℝ)) (p : X) (hμ : Continuous (backwardProbabilityIn e t p))

include hd hμ in
/-- Every classified tangent at infinity is a genuine measured round
shrinking cylinder as soon as one native tangent at the same pole is
round and every scale sequence is precompact into the classified models. -/
theorem classified_tangentAtInfinity_isRound
    {R₁ R₂ : MeasuredHalfPlaneModel.{v}} (hc : HasTriangleSlabCompactness e t p R₁ R₂)
    {Q₀ Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (hr : IsRoundShrinkingCylinder Q₀)
    (h₀ : F.IsTangentFlowAtInfinity t (e t p) Q₀) (h : F.IsTangentFlowAtInfinity t (e t p) Q)
    (hQ : HasClassifiedTriangleSlab R₁ R₂ Q) : IsRoundShrinkingCylinder Q := by
  obtain ⟨s₀, hs₀, hq₀⟩ := exists_reciprocalScale_of_tangentAtInfinity h₀
  obtain ⟨s, hs, hq⟩ := exists_reciprocalScale_of_tangentAtInfinity h
  have hv (D : ℝ≥0) (hD : π ≤ D) : windowSlabProbe Q D = windowSlabProbe Q₀ D := by
    have hlim := classified_window_tendsto e hd t p hμ hc hr hs₀ hq₀ D hD s hs
    exact tendsto_nhds_unique
      (tendsto_windowSlabProbe_of_tangent e hd t p hμ hq D (hQ.window_values hr D hD).1) hlim
  exact hQ.round_of_equal_windows hr (hv _ le_rfl)
    (hv _ (show π ≤ 2 * π by linarith [Real.pi_pos]))

end
end BryantBlueprint.SphericalEnd
