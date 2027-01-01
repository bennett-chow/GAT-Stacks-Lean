/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FutureContinuousDilation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedMarkedSlice
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundParabolicDilation

/-! # Undoing the dilation at a specified whole cylinder slice -/
noncomputable section
open Set Function Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped NNReal ENNReal Topology
universe u
namespace BryantBlueprint.SphericalEnd

private def MetricRoundAt {I : Set ℝ} (V : MetricFlowPair.{u} I) (s : Iio (0 : ℝ)) : Prop :=
  ∃ (h : (s : ℝ) ∈ V.times) (θ : V.flow.Slice ⟨s,h⟩ ≃ RoundCylinder),
    ∀ x y, edist x y = cylinderSliceEDist s (θ x) (θ y)

private theorem metricRoundAt_cast {I J : Set ℝ} (h : I = J) (V : MetricFlowPair.{u} I)
    (s : Iio (0 : ℝ)) : MetricRoundAt (h ▸ V : MetricFlowPair.{u} J) s ↔ MetricRoundAt V s := by
  cases h
  rfl

private theorem cast_future {I J : Set ℝ} (h : I = J) (V : MetricFlowPair.{u} I)
    (hf : V.flow.IsFutureContinuous) : (h ▸ V : MetricFlowPair.{u} J).flow.IsFutureContinuous := by
  cases h
  exact hf

private theorem cast_concentration {I J : Set ℝ} (h : I = J) (V : MetricFlowPair.{u} I)
    {H : ℝ≥0} (hc : V.flow.IsHConcentrated H) :
    (h ▸ V : MetricFlowPair.{u} J).flow.IsHConcentrated H := by
  cases h
  exact hc

private theorem cast_full {I J : Set ℝ} (h : I = J) (V : MetricFlowPair.{u} I)
    (hf : V.times = I) : (h ▸ V : MetricFlowPair.{u} J).times = J := by
  cases h
  exact hf

variable (V : MetricFlowPair.{u} (Iic (0 : ℝ))) (a : ℝ≥0) [NeZero a]

theorem dilatedPast_futureContinuous {H : ℝ≥0} (hH : V.flow.IsHConcentrated H)
    (hz : V.HasSingletonSlice 0) (hf : V.flow.IsFutureContinuous) :
    (dilatedPast V a).flow.IsFutureContinuous :=
  cast_future _ _ (V.futureContinuous_parabolicRescale a 0 hH
    (fun t => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (variance_le_of_singleton_zero hH hz t)) hf)

theorem dilatedPast_concentrated {H : ℝ≥0} (hH : V.flow.IsHConcentrated H) :
    (dilatedPast V a).flow.IsHConcentrated H :=
  cast_concentration _ _ ((V.flow.isHConcentrated_parabolicRescale_iff a 0 H).mpr hH)

theorem dilatedPast_full_times (h : V.times = Iic 0) : (dilatedPast V a).times = Iic 0 := by
  apply cast_full
  rw [parabolicRescale_times,h]

private theorem metricRoundAt_of_scaled {s : Iio (0 : ℝ)} (hs : (s : ℝ) ∈ V.times)
    (hr : MetricRoundAt (V.parabolicRescale a 0)
      ⟨(a : ℝ) ^ 2 * s, mul_neg_of_pos_of_neg sq_scale_pos s.2⟩) : MetricRoundAt V s := by
  obtain ⟨_,θ,hθ⟩ := hr
  let p : V.times := ⟨s,hs⟩
  let v : parabolicTimes V.times a 0 := parabolicPostTime p
  have hs' : (v : ℝ) = (a : ℝ) ^ 2 * s := add_zero _
  have h := hs' ▸ (show v.val ∈ (V.parabolicRescale a 0).times from v.2)
  let v' : parabolicTimes V.times a 0 := ⟨(a : ℝ) ^ 2 * s,h⟩
  have hv : v = v' := Subtype.ext hs'
  let E := V.flow.parabolicPostEquiv a 0 p
  let j := V.flow.parabolicRescale a 0 |>.sliceCongr hv
  let ha : 0 < (a:ℝ) := NNReal.coe_pos.mpr (NeZero.pos a)
  let A := roundAxisDilation (a:ℝ) ha
  let φ := E.toEquiv.trans (j.toEquiv.trans (θ.trans A.symm.toEquiv))
  refine ⟨hs,φ,fun x y => ?_⟩
  apply (ENNReal.mul_right_inj (ENNReal.coe_ne_zero.mpr (NeZero.ne a)) ENNReal.coe_ne_top).mp
  have hxy := hθ (j (E x)) (j (E y))
  have hx (z : V.flow.Slice p) : A (φ z) = θ (j (E z)) := A.apply_symm_apply _
  have he : (ENNReal.ofReal (a:ℝ)) = a := ENNReal.ofReal_coe_nnreal
  calc
    (a:ℝ≥0∞)*edist x y = edist (j (E x)) (j (E y)) := by
      rw [j.isometry.edist_eq]
      exact (V.flow.edist_parabolicPostEquiv a 0 p x y).symm
    _ = _ := hxy
    _ = (a:ℝ≥0∞)*cylinderSliceEDist s (φ x) (φ y) := by
      rw [← hx x,← hx y,← he]
      exact roundAxisDilation_edist ha s (φ x) (φ y)

/-- A whole marked slice at scale a is a whole marked slice at the original time.
The spherical coefficient and the axial coordinate are both unscaled. -/
theorem roundSliceMarking_of_dilatedPast {s : Iio (0 : ℝ)} (hs : (s : ℝ) ∈ V.times)
    (h : Nonempty (RoundSliceMarking (dilatedPast V a) ((a : ℝ) ^ 2 * s))) :
    Nonempty (RoundSliceMarking V s) := by
  let t : Iio (0 : ℝ) := ⟨(a : ℝ) ^ 2 * s, mul_neg_of_pos_of_neg sq_scale_pos s.2⟩
  obtain ⟨m⟩ := h
  have ht : MetricRoundAt (dilatedPast V a) t := ⟨m.mem,m.equiv,m.metric⟩
  obtain ⟨hs,θ,hθ⟩ := metricRoundAt_of_scaled V a hs ((metricRoundAt_cast _ _ t).mp ht)
  exact ⟨⟨hs,s.2,θ,hθ⟩⟩

/-- Every negative time before −4 occurs at normalized time −1 under some
positive length dilation at most one half. -/
theorem ancient_round_markings_of_dilations (hV : Iio (0 : ℝ) ⊆ V.times)
    (hm : ∀ (a : ℝ≥0) (_ : NeZero a), (a : ℝ) ≤ 1 / 2 →
      Nonempty (RoundSliceMarking (dilatedPast V a) (-1))) (t : ℝ) (ht : t < -4) :
    Nonempty (RoundSliceMarking V t) := by
  have ht₀ : t < 0 := by linarith
  have hk : 0 < Real.sqrt (-t) := Real.sqrt_pos.mpr (neg_pos.mpr ht₀)
  let b : ℝ≥0 := ⟨(Real.sqrt (-t))⁻¹,(inv_pos.mpr hk).le⟩
  let : NeZero b := ⟨NNReal.coe_ne_zero.mp (inv_pos.mpr hk).ne'⟩
  have hroot := Real.sq_sqrt (neg_nonneg.mpr ht₀.le)
  have htwo : 2 ≤ Real.sqrt (-t) := by nlinarith
  have hsmall : (b:ℝ) ≤ 1/2 := by
    change (Real.sqrt (-t))⁻¹ ≤ 1/2
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) htwo
  have heq : (b:ℝ)^2*t = -1 := by
    change (Real.sqrt (-t))⁻¹^2*t = -1
    rw [inv_pow,hroot]
    field_simp [ht₀.ne]
  exact roundSliceMarking_of_dilatedPast V b (s := ⟨t,ht₀⟩) (hV ht₀)
    (heq ▸ hm b inferInstance hsmall)

end BryantBlueprint.SphericalEnd
