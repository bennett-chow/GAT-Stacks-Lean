/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularPartHeat
import RicciFlow.Bamler.Spacetime.TimeIndependenceHConcentrated

/-! # Attainment of the regular initial trace for the original heat evolution

The bounded datum is continuous only on the four-dimensional regular slice.
Its zero extension across the singular slice is tested on the original rows.
Bamler III v2, Theorem 15.28(d), subtraction preceding `eq_int_uv_tpp`.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow
open scoped Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {h : ℝ} (F : MetricFlow.{u} (Iio h))

/-- The original forward evolution of the initial regular trace, extended
by zero to times before the initial slice. -/
def regularTraceKernelEvolution (s : Iio h) (u : F.Slice s → ℝ) (w : F.SpaceTime) : ℝ :=
  if hs : s ≤ w.time then
    ∫ x in {x | F.HasLocalDimension ⟨s, x⟩ 4}, u x ∂F.kernel s w.time hs w.point
  else 0

/-- Right continuity in the full spacetime topology at each regular initial
point for bounded data that may jump across the singular set. -/
theorem regularTraceKernelEvolution_continuousWithinAt_initial {H : ℝ≥0}
    (hH : F.IsHConcentrated H) (s : Iio h) (u : F.Slice s → ℝ)
    (hu : ContinuousOn u {x | F.HasLocalDimension ⟨s, x⟩ 4})
    {C : ℝ} (hC : ∀ x, F.HasLocalDimension ⟨s, x⟩ 4 → |u x| ≤ C)
    (x : F.Slice s) (hx : F.HasLocalDimension ⟨s, x⟩ 4) :
    ContinuousWithinAt (regularTraceKernelEvolution F s u) {w | s ≤ w.time} ⟨s, x⟩ := by
  classical
  let U := {y : F.Slice s | F.HasLocalDimension ⟨s, y⟩ 4}
  have ho : IsOpen U := isOpen_four_regular_slice F s
  let f := U.indicator u
  have hm : Measurable f := hu.measurable_piecewise continuous_const.continuousOn ho.measurableSet
  have hb (y : F.Slice s) : ‖f y‖ ≤ |C| := by
    by_cases hy : y ∈ U
    · simpa only [f, indicator_of_mem hy, Real.norm_eq_abs] using (hC y hy).trans (le_abs_self C)
    · simp [f, hy]
  have hf : ContinuousAt f x := by
    apply (hu.continuousAt (ho.mem_nhds hx)).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hx] with y hy
    exact indicator_of_mem hy u
  obtain ⟨φ, _, _, ⟨p, hp⟩⟩ := hx
  have he : (p.2 : ℝ) = s := congrArg (fun z : F.SpaceTime => (z.time : ℝ)) hp
  have hsφ : (s : ℝ) ∈ φ.times := he ▸ p.2.2
  let hJ := φ.times_inter_Ici_subset (s : ℝ)
  let s₀ : ↥(φ.times ∩ Ici (s : ℝ)) := ⟨(s : ℝ), hsφ, self_mem_Ici⟩
  let V := heatFlowOfInitial (F.restrict hJ) s₀ (fun t => t.2.2) f hm |C| hb
  have hleft : IsLeftAccumulationTime (Iio h) s :=
    isLeftAccumulationTime_of_ordConnected ordConnected_Iio s
      ⟨⟨(s : ℝ) - 1,
        show (s : ℝ) - 1 < h from (sub_lt_self _ one_pos).trans (mem_Iio.mp s.2)⟩,
        show (s : ℝ) - 1 < s from sub_lt_self _ one_pos⟩
  have hcx : φ.slice ⟨s, hsφ⟩ p.1 = x := by
    obtain ⟨a, t⟩ := p
    cases hp
    rfl
  have htrace := initialDataAttainment_of_isHConcentrated hH φ s hsφ hleft V
    (show ∃ B, ∀ t y, |V.value t y| ≤ B from ⟨|C|, fun t y => by
      let : IsProbabilityMeasure ((F.restrict hJ).kernel s₀ t t.2.2 y) :=
        ((F.restrict hJ).kernelProbability s₀ t t.2.2 y).property
      simpa only [V, heatFlowOfInitial, Real.norm_eq_abs, Measure.real, measure_univ,
        ENNReal.toReal_one, mul_one] using
        (norm_integral_le_of_norm_le_const (μ := (F.restrict hJ).kernel s₀ t t.2.2 y)
          (Eventually.of_forall hb))⟩) p.1 (by
        change ContinuousAt (V.value s₀) _
        rw [show V.value s₀ = f from heatFlowOfInitial_initial _ _ _ _ _ _ _, hcx]
        exact hf)
  let S := {w : F.SpaceTime | s ≤ w.time}
  let Z := φ.toSpaceTime ⁻¹' S
  let T (q : φ.Carrier × φ.times) : ℝ × φ.Carrier := ((q.2 : ℝ), q.1)
  have hT : Continuous T := (continuous_subtype_val.comp continuous_snd).prodMk continuous_fst
  have hTp : T p = ((s : ℝ), p.1) := Prod.ext he rfl
  have ht := (htrace.comp_of_eq hT.continuousAt.continuousWithinAt
    (show MapsTo T Z ((φ.times ∩ Ici (s : ℝ)) ×ˢ univ) from
      fun q hq => ⟨⟨q.2.2, hq⟩, mem_univ _⟩) hTp)
  rw [← hp]
  change Tendsto _ (𝓝[S] (φ.toSpaceTime p)) _
  rw [← φ.isOpenEmbedding_toSpaceTime.map_nhdsWithin_preimage_eq S p, tendsto_map'_iff]
  have hpZ : p ∈ Z := by change s ≤ (φ.toSpaceTime p).time; rw [hp]
  apply ht.congr_of_eventuallyEq_of_mem _ hpZ
  filter_upwards [self_mem_nhdsWithin] with q hq
  change regularTraceKernelEvolution F s u (φ.toSpaceTime q) = φ.pullback hJ V q.2 q.1
  rw [φ.pullback_of_mem hJ V ⟨q.2.2, hq⟩ q.2.2]
  change (if hs : s ≤ (φ.toSpaceTime q).time then _ else 0) =
    ∫ y, f y ∂F.kernel s (φ.toSpaceTime q).time hq (φ.toSpaceTime q).point
  change s ≤ (φ.toSpaceTime q).time at hq
  rw [dite_eq_left hq, show f = U.indicator u from rfl, integral_indicator ho.measurableSet]

end RicciFlow.VolumeDichotomy
