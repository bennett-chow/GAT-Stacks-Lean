/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CenterConvergence
import RicciFlow.Bamler.MetricFlow.RestrictionTopology
/-! # Separability of metric-flow space-time
Journal Proposition 3.34(i). The countable dense set is constructed from
countably many dense times and countable dense sets in their metric slices.
Actual H-centers and kernel comparison prove density in the natural topology.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}

/-- A dense set of times meets every strict-past interval at a left-accumulation time. -/
theorem exists_mem_dense_strictPast {Q : Set I} (hQ : Dense Q) (t : I)
    (ht : IsLeftAccumulationTime I t) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : I, s ∈ Q ∧ (t : ℝ) - ε < s ∧ s < t := by
  obtain ⟨p, hp, hpl, hpu⟩ := ht ε hε
  have hopen : IsOpen {s : I | (t : ℝ) - ε < s ∧ (s : ℝ) < t} :=
    isOpen_Ioo.preimage continuous_subtype_val
  obtain ⟨s, ⟨hsl, hsu⟩, hsQ⟩ := dense_iff_inter_open.mp hQ _ hopen ⟨⟨p, hp⟩, hpl, hpu⟩
  exact ⟨s, hsQ, hsl, hsu⟩

/-- Dense slices over dense times meet each defined positive-radius parabolic ball. -/
theorem exists_dense_slice_point_mem_parabolicBall (F : MetricFlow.{u} I) {H : ℝ≥0}
    (hF : F.IsHConcentrated H) (Q : Set I) (hQ : Dense Q)
    (D : ∀ t : I, Set (F.Slice t)) (hD : ∀ t, Dense (D t))
    (x : F.SpaceTime) (hx : IsLeftAccumulationTime I x.time)
    (r : ℝ≥0) (hr : 0 < r) (hb : (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I) :
    ∃ t : I, ∃ _ : t ∈ Q, ∃ y ∈ D t,
      (⟨t, y⟩ : F.SpaceTime) ∈ F.parabolicBall x r hb := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hg : Continuous (fun a : ℝ => Real.sqrt ((H : ℝ) * ((x.time : ℝ) - a))) :=
    Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.sub continuous_id))
  obtain ⟨δ, hδ, hgδ⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := (x.time : ℝ)))
    ((r : ℝ) / 2) (by positivity)
  have hsmall : 0 < min δ ((r : ℝ) ^ 2) := lt_min hδ (sq_pos_of_pos hrR)
  obtain ⟨t, htQ, htl, htt⟩ := exists_mem_dense_strictPast hQ x.time hx _ hsmall
  have httR : (t : ℝ) < x.time := htt
  have hdist : dist (t : ℝ) x.time < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr httR)]
    have := min_le_left δ ((r : ℝ) ^ 2)
    linarith
  have hroot : Real.sqrt ((H : ℝ) * ((x.time : ℝ) - t)) < (r : ℝ) / 2 := by
    have hh := hgδ hdist
    simpa only [sub_self, mul_zero, Real.sqrt_zero, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)] using hh
  obtain ⟨z, hz⟩ := F.exists_isHCenter hF t x.time htt.le x.point
  obtain ⟨y, hyball, hyD⟩ := Metric.dense_iff.mp (hD t) z ((r : ℝ) / 2) (by positivity)
  have hyz : dist y z < (r : ℝ) / 2 := hyball
  have htransport : wassersteinOnePrimal (Measure.dirac y).toProbabilityMeasure
      (F.kernelProbability t x.time htt.le x.point) < (r : ℝ≥0∞) := by
    calc
      _ ≤ wassersteinOnePrimal (Measure.dirac y).toProbabilityMeasure
          (Measure.dirac z).toProbabilityMeasure +
        wassersteinOnePrimal (Measure.dirac z).toProbabilityMeasure
          (F.kernelProbability t x.time htt.le x.point) :=
        wassersteinOnePrimal_triangle _ _ _
      _ ≤ edist y z + ENNReal.ofReal (Real.sqrt ((H : ℝ) * ((x.time : ℝ) - t))) := by
        rw [wassersteinOnePrimal_eq_wassersteinOne, wassersteinOne_dirac_dirac]
        exact add_le_add le_rfl (F.wassersteinOnePrimal_le_of_isHCenter t x.time htt.le hz)
      _ < (r : ℝ≥0∞) := by
        rw [edist_dist, ← ENNReal.ofReal_add dist_nonneg (Real.sqrt_nonneg _)]
        apply (ENNReal.ofReal_lt_coe_iff (add_nonneg dist_nonneg (Real.sqrt_nonneg _))).mpr
        linarith
  let s : I := ⟨(x.time : ℝ) - (r ^ 2 : ℝ≥0), hb⟩
  have hst : s ≤ t := by
    change (x.time : ℝ) - (r ^ 2 : ℝ≥0) ≤ t
    simp only [NNReal.coe_pow]
    have := min_le_right δ ((r : ℝ) ^ 2)
    linarith
  refine ⟨t, htQ, y, hyD, hst, ?_, ?_⟩
  · change (t : ℝ) ≤ (x.time : ℝ) + (r ^ 2 : ℝ≥0)
    exact httR.le.trans (le_add_of_nonneg_right (NNReal.coe_nonneg _))
  · have hcon := F.wassersteinOnePrimal_kernel_mono_of_terminal_times
      s t t x.time hst le_rfl htt.le y x.point
    rw [F.kernelProbability_self] at hcon
    rw [wassersteinOnePrimal_comm]
    exact hcon.trans_lt htransport

/-- The union of dense slice sets over dense times is dense in natural space-time. -/
theorem dense_spaceTime_of_dense_slices (F : MetricFlow.{u} I) {H : ℝ≥0}
    (hF : F.IsHConcentrated H) (hI : ∀ t : I, IsLeftAccumulationTime I t)
    (Q : Set I) (hQ : Dense Q) (D : ∀ t : I, Set (F.Slice t)) (hD : ∀ t, Dense (D t)) :
    Dense (⋃ t ∈ Q, (fun y : F.Slice t => (⟨t, y⟩ : F.SpaceTime)) '' D t) := by
  intro x
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨r, hr, hb, hsub⟩ := (F.mem_nhds_iff_exists_parabolicBall x (hI x.time) U).mp hU
  obtain ⟨t, ht, y, hy, hmem⟩ :=
    F.exists_dense_slice_point_mem_parabolicBall hF Q hQ D hD x (hI x.time) r hr hb
  exact ⟨⟨t, y⟩, hsub hmem, mem_iUnion.mpr ⟨t, mem_iUnion.mpr ⟨ht, ⟨y, hy, rfl⟩⟩⟩⟩

/-- An H-concentrated flow with left-accumulating times has an actual countable dense set. -/
theorem exists_countable_dense_spaceTime (F : MetricFlow.{u} I) {H : ℝ≥0}
    (hF : F.IsHConcentrated H) (hI : ∀ t : I, IsLeftAccumulationTime I t) :
    ∃ S : Set F.SpaceTime, S.Countable ∧ Dense S := by
  classical
  obtain ⟨Q, hQc, hQd⟩ := exists_countable_dense I
  choose D hDc hDd using (fun t : I => exists_countable_dense (F.Slice t))
  refine ⟨⋃ t ∈ Q, (fun y : F.Slice t => (⟨t, y⟩ : F.SpaceTime)) '' D t, ?_, ?_⟩
  · exact hQc.biUnion (fun t _ => (hDc t).image _)
  · exact F.dense_spaceTime_of_dense_slices hF hI Q hQd D hDd

/-- The natural topology is separable when every time is approached from below. -/
theorem separableSpace_of_isHConcentrated (F : MetricFlow.{u} I) {H : ℝ≥0}
    (hF : F.IsHConcentrated H) (hI : ∀ t : I, IsLeftAccumulationTime I t) :
    SeparableSpace F.SpaceTime :=
  ⟨F.exists_countable_dense_spaceTime hF hI⟩

/-- An H-concentrated flow over a left-open interval is separable. -/
theorem separableSpace_of_isHConcentrated_interval (F : MetricFlow.{u} I) {H : ℝ≥0}
    (hF : F.IsHConcentrated H) (hI : I.OrdConnected) [NoMinOrder I] :
    SeparableSpace F.SpaceTime :=
  F.separableSpace_of_isHConcentrated hF
    (fun t => isLeftAccumulationTime_of_ordConnected hI t (exists_lt t))

end Bamler.MetricFlow
