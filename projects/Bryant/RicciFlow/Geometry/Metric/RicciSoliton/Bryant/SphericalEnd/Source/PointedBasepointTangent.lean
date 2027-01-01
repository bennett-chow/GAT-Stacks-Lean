/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PointedBasepoint
import RicciFlow.Bamler.MetricFlow.PairIntrinsicTriangle
import RicciFlow.Bamler.MetricFlow.PairRescalingDistance
import RicciFlow.Bamler.MetricFlow.TangentFlow

/-!
# Tangents at infinity are independent of the basepoint within a time slice

A space rescaling by a factor `c` makes the change of basepoint cost at most
`c * edist p q`. The comparison holds on the actual common ambient time window,
including when the original ambient time set has gaps. Taking the original scale sequence
gives the very same limiting measured metric-flow pair, as used in Appendix A of
Bamler–Chow–Deng–Ma–Zhang.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
universe u

namespace Bamler.MetricFlowPair
open MetricFlow
variable {I : Set ℝ}

/-- Comparing to any candidate past tangent at a second basepoint costs at most the
rescaled terminal distance in addition to the original comparison cost. -/
theorem pastTangentDistance_pointedPast_le (P : MetricFlowPair.{u} I) (t : P.times)
    (p q : P.flow.Slice t) (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) (c : ℝ≥0) [NeZero c]
    (T : ℝ) :
    (P.pointedPast t q).pastTangentDistance t Q c T ≤
      c * edist p q + (P.pointedPast t p).pastTangentDistance t Q c T := by
  let K := I ∩ Iic (t : ℝ)
  let W := K ∩ Icc ((t : ℝ) - T / (c : ℝ) ^ 2) t
  have hW : W ⊆ K := inter_subset_left
  let Z := -((c : ℝ) ^ 2 * t)
  have hw : pastWindow K t c T = parabolicTimes W c Z := by
    change parabolicTimes K c Z ∩ Icc (-T) 0 =
      parabolicTimes K c Z ∩ parabolicTimes (Icc ((t : ℝ) - T / (c : ℝ) ^ 2) t) c Z
    rw [shiftTimes_Icc (c := c) (T := (t : ℝ))]
  let U := P.pointedPast t q
  let V := P.pointedPast t p
  have hscale := fDistance_parabolicRescale_restrict c Z U V hW ∅
  rw [parabolicTimes_empty] at hscale
  have hrestricted := P.fDistance_restrict_pointedPast_le_edist t q p hW (empty_subset _)
  rw [edist_comm q p] at hrestricted
  refine (fDistance_triangle _ ((V.shiftRescale t c).restrict
    (pastWindow_subset_domain K t c T)) _ ∅).trans (add_le_add ?_ le_rfl)
  refine (fDistance_restrict_congr (U.shiftRescale t c) (V.shiftRescale t c)
    (pastWindow_subset_domain K t c T) (parabolicTimes_mono hW) hw ∅).le.trans ?_
  exact hscale.le.trans (mul_le_mul_right hrestricted _)

/-- A tangent along specified scales tending to zero can be based at any other point of
the same time slice. The scale sequence and the limiting pair are unchanged. -/
theorem IsTangentFlowAlong.changeBasepoint_of_tendsto_zero
    {P : MetricFlowPair.{u} I} {t : P.times} {p : P.flow.Slice t}
    {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} {scale : ℕ → ℝ≥0} [∀ k, NeZero (scale k)]
    (h : P.IsTangentFlowAlong t p Q scale)
    (hscale : Tendsto (fun k => (scale k : ℝ)) atTop (𝓝 0)) (q : P.flow.Slice t) :
    P.IsTangentFlowAlong t q Q scale := by
  refine ⟨h.1, fun T hT => ?_, h.2.2⟩
  have hc : Tendsto (fun k => (scale k : ℝ≥0∞)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hscale
  have hd : Tendsto (fun k => (scale k : ℝ≥0∞) * edist p q) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const hc (Or.inr (edist_ne_top p q))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hd.add (h.2.1 T hT)) (fun _ => bot_le)
    (fun k => P.pastTangentDistance_pointedPast_le t p q Q _ T)

/-- Fixed-time basepoint independence of the full set of measured tangent flows at infinity. -/
theorem isTangentFlowAtInfinity_iff_of_same_time (P : MetricFlowPair.{u} I) (t : P.times)
    (p q : P.flow.Slice t) (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) :
    P.IsTangentFlowAtInfinity t p Q ↔ P.IsTangentFlowAtInfinity t q Q := by
  constructor <;> rintro ⟨scale, hs, hscale, h⟩
  · let := hs
    exact ⟨scale, hs, hscale, h.changeBasepoint_of_tendsto_zero hscale q⟩
  · let := hs
    exact ⟨scale, hs, hscale, h.changeBasepoint_of_tendsto_zero hscale p⟩

end Bamler.MetricFlowPair
