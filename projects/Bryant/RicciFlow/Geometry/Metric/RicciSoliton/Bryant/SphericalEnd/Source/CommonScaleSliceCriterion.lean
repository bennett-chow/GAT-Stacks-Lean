/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PastDilationCriterion
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedSliceDilation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RepresentativeSequence

/-! # Detecting a single normalized metric slice of a full representative

A raw almost-everywhere isometry can omit the test time. The observation is
therefore made on every fully defined future-continuous tangent at zero window
distance. Convergence along the same original physical scales supplies that zero.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped NNReal ENNReal Topology
universe u
namespace BryantBlueprint.SphericalEnd
variable {I : Set ℝ} (F : MetricFlow.{u} I) (t : I) (x : F.Slice t)
  (Q : MetricFlowPair.{u} (Iic (0 : ℝ)))

theorem modelWindowDistance_triangle (U V Q : MetricFlowPair.{u} (Iic (0 : ℝ))) (T : ℝ) :
    modelWindowDistance U Q T ≤ modelWindowDistance U V T + modelWindowDistance V Q T :=
  fDistance_triangle _ _ _ ∅

theorem modelWindowDistance_zero_of_common_scales (hI : Iic (t : ℝ) ⊆ I)
    {V W : MetricFlowPair.{u} (Iic (0 : ℝ))} {c : ℕ → ℝ≥0} [∀ n, NeZero (c n)]
    (hv : F.IsTangentFlowAlong t x V c) (hw : F.IsTangentFlowAlong t x W c) {T : ℝ}
    (hT : 0 < T) : modelWindowDistance V W T = 0 := by
  apply le_antisymm _ bot_le
  have h := (hv.2.1 T hT).add (hw.2.1 T hT)
  rw [add_zero] at h
  exact le_of_tendsto_of_tendsto tendsto_const_nhds h (.of_forall fun n =>
    modelWindowDistance_le_via_blowdown F t x hI V W (c n) T)

private def SliceObserved (H : ℝ≥0) (V : MetricFlowPair.{u} (Iic (0 : ℝ))) : Prop :=
  ∀ W : MetricFlowPair.{u} (Iic (0 : ℝ)), F.IsTangentFlowAtInfinity t x W →
    W.times = Iic 0 → W.flow.IsFutureContinuous → W.flow.IsHConcentrated H →
    (∀ T : ℝ, 0 < T → modelWindowDistance W V T = 0) →
    Nonempty (RoundSliceMarking W (-1))

/-- Whole-flow uniqueness at one physical pole from exact single-slice recognition
for nearby full representatives and forward continuation from a round ancient ray.
A canonical representative can be chosen afresh for each actual tangent. -/
theorem tangentAtInfinity_isometric_of_single_slice_and_ancient_ray
    (hI : Iic (t : ℝ) ⊆ I) {H : ℝ≥0} (hH : F.IsHConcentrated H)
    (hQ : IsRoundShrinkingCylinder Q) (htan : F.IsTangentFlowAtInfinity t x Q)
    (hseq : ∀ W : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ)),
      (∀ i, F.IsTangentFlowAtInfinity t x (W i)) →
      (∀ i, (W i).times = Iic 0) → (∀ i, (W i).flow.IsFutureContinuous) →
      (∀ i, (W i).flow.IsHConcentrated H) →
      (∀ T : ℝ, 0 < T → Tendsto (fun i => modelWindowDistance (W i) Q T) atTop (𝓝 0)) →
      ∃ i, Nonempty (RoundSliceMarking (W i) (-1)))
    (hrep : ∀ V, F.IsTangentFlowAtInfinity t x V →
      ∃ (W : MetricFlowPair.{u} (Iic (0 : ℝ))) (e : V.AEIsometry W),
      0 ∈ e.times ∧ W.times = Iic 0 ∧ W.flow.IsHConcentrated H ∧ W.flow.IsFutureContinuous ∧
        ((∀ s : ℝ, s < -4 → Nonempty (RoundSliceMarking W s)) → Nonempty (W.AEIsometry Q))) :
    ∀ V, F.IsTangentFlowAtInfinity t x V → Nonempty (V.AEIsometry Q) := by
  apply tangentAtInfinity_isometric_of_sequential_observation_on_past F t x Q hI hH hQ htan
    (SliceObserved F t x H)
  · intro V hV hlim
    classical
    by_contra! hn
    have hh (i : ℕ) := hn i
    simp only [SliceObserved,not_forall,exists_prop,not_nonempty_iff] at hh
    choose W hw htimes hfut hconc hzero hbad using hh
    obtain ⟨i,hi⟩ := hseq W hw htimes hfut hconc (fun T hT => by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim T hT)
        (fun _ => bot_le)
      intro i
      have htriangle := modelWindowDistance_triangle (W i) (V i) Q T
      simpa only [hzero i T hT,zero_add] using htriangle)
    exact (hbad i).false hi.some
  · intro V hV hg
    obtain ⟨W,e,he,hfull,hconc,hfut,hanc⟩ := hrep V hV
    obtain ⟨c,hc,hz,hv⟩ := hV
    let := hc
    have hw := hv.of_aeIsometry e he
    apply Nonempty.map e.trans (hanc ?_)
    apply ancient_round_markings_of_dilations W (Iio_subset_Iic_self.trans hfull.symm.subset)
    intro a ha ha₁
    let := ha
    have hv' := tangentAlong_dilatedPast F t x hI hv a
    have hw' := tangentAlong_dilatedPast F t x hI hw a
    have hz' : Tendsto (fun n => ((a*c n : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
      simpa only [NNReal.coe_mul,mul_zero] using hz.const_mul (a:ℝ)
    exact hg a ha ha₁ (dilatedPast W a) ⟨_,fun _ => inferInstance,hz',hw'⟩
      (dilatedPast_full_times W a hfull) (dilatedPast_futureContinuous W a hconc hw.1 hfut)
      (dilatedPast_concentrated W a hconc)
      (fun _ hT => modelWindowDistance_zero_of_common_scales F t x hI hw' hv' hT)

end BryantBlueprint.SphericalEnd
