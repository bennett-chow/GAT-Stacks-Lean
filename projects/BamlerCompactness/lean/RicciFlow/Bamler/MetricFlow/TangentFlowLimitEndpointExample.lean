/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.TangentFlowLimitExample
import RicciFlow.MeasureTheory.Measure.OrdConnectedInterior
/-! # Tangent flows of a whole-domain limit whose sources miss its closed left endpoint
A consumer of journal Theorem 6.24 from convergence on the whole limit domain
(`ConvergesWithin.exists_convergesWithinOnCompacts_tangentFlow`). The construction is main's
receiving fixture `WholeDomainEndpointProbe` (receiving review of the earlier revision,
`EndpointAndRegression.lean`), copied here with descriptive names.

The one-point pairs over the source intervals `(-1, 0]` converge to the one-point pair over the
limit interval `[-1, 0]` within the trivial correspondence on the WHOLE limit domain (journal
Definition 6.1): the missing time `-1` is exceptional, and every within-distance vanishes. All
ambient domains are intervals, all flows are `0`-concentrated, `0` is an actual time of every
pair, and the one-point pair over `(-∞, 0]` is a tangent flow of the limit at its point at time
`0` along the scales `k + 1 → ∞`, both for the pair and for its flow. But the compact interval
`[-1, 0]` of the limit interval never lies in the source intervals: convergence on compact
time-intervals fails (`not_endpoint_convergesWithinOnCompacts`), and so does the hypothesis
`hincl` of the earlier whole-domain wrapper (`not_eventually_Icc_subset`). The repaired theorem
applies with exactly the source hypotheses (`endpoint_tangentFlowLimit`), and the points converge
on the compact intervals of the CLOSED hull `[-1, 0] ∩ (-∞, 0) = [-1, 0)` of the open past,
including the intervals `[-1, b]` that reach the endpoint `-1` missing from every source.

The missing endpoint is harmless, in general because journal Theorem 6.19 holds under
whole-domain convergence on the closed hull (`ConvergesWithin.exists_pointConvergesWithinIn`), and
here also directly: the retained set is empty, so the exceptional sets of journal Definition 6.7
may contain `-1`. The closed hull differs from its interior part
`interior [-1, 0] ∩ (-∞, 0) = (-1, 0)` by exactly the missing endpoint, a null set
(`endpoint_hull_sdiff`; in general `Set.OrdConnected.inter_Iio_diff_interior_subset`). Since the
slices are points, EVERY choice of points converges on the closed hull
(`endpoint_pointConvergesWithinIn`); `endpoint_hulls` collects the comparison of the two hulls.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure Set Filter
open scoped ENNReal NNReal Topology
noncomputable section

namespace Bamler.MetricFlowPair.WholeDomainEndpoint
open Bamler MetricFlow MetricFlow.Correspondence MetricFlowPair

/-- The limit interval `[-1, 0]`, also the ambient time set of the correspondence. -/
abbrev endpointAmbient : Set ℝ := Icc (-1 : ℝ) 0

/-- The ambient intervals: `[-1, 0]` for the limit and `(-1, 0]` for every source. -/
def endpointDomain : Option ℕ → Set ℝ
  | none => endpointAmbient
  | some _ => Ioc (-1) 0

/-- The point-mass conjugate heat flow of the one-point flow. -/
def endpointConjugate (S : Set ℝ) : (onePoint S).ConjugateHeatFlow where
  probability _ := (Measure.dirac PUnit.unit).toProbabilityMeasure
  reproduction _ _ _ := Measure.bind_dirac.symm

/-- The point mass on the point has full support. -/
theorem support_dirac_unit : (Measure.dirac PUnit.unit : Measure PUnit).support = univ := by
  apply eq_univ_of_forall
  intro x
  cases x
  apply (Measure.mem_support_iff_forall PUnit.unit).mpr
  intro U hU
  rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
  exact zero_lt_one

/-- The one-point pairs over the ambient intervals, defined at every ambient time. -/
abbrev endpointPair (o : Option ℕ) : MetricFlowPair (endpointDomain o) :=
  ofConjugateHeatFlow (onePoint (endpointDomain o)) (endpointConjugate (endpointDomain o))
    (fun _ => support_dirac_unit)

/-- All ambient domains are intervals. -/
theorem ordConnected_endpointDomain (o : Option ℕ) : (endpointDomain o).OrdConnected := by
  cases o <;> dsimp [endpointDomain, endpointAmbient] <;> infer_instance

/-- The time `0` is an actual time of every pair. -/
theorem zero_mem_endpointPair_times (o : Option ℕ) : (0 : ℝ) ∈ (endpointPair o).times := by
  cases o <;> norm_num [endpointPair, ofConjugateHeatFlow, endpointDomain, endpointAmbient]

/-- The trivial correspondence over `[-1, 0]`, embedding every pair at every ambient time. -/
def endpointCorrespondence :
    Correspondence.{0, 0} (fun o => (endpointPair o).flow) endpointAmbient where
  Space _ := PUnit.{1}
  metric _ := inferInstance
  times := endpointDomain
  subset_domain _ := subset_rfl
  subset_ambient o := by
    cases o
    · exact subset_rfl
    · exact Ioc_subset_Icc_self
  embedding _ _ _ := PUnit.unit
  isometry_embedding _ _ := Isometry.of_dist_eq fun _ _ => rfl

/-- **The compact window fails.** The compact interval `[-1, 0]` of the limit interval never lies
in the source intervals: the hypothesis `hincl` of the earlier whole-domain wrapper fails. -/
theorem not_eventually_Icc_subset : ¬ ∀ a b : ℝ, Icc a b ⊆ endpointDomain none →
    ∀ᶠ n in atTop, Icc a b ⊆ endpointDomain (some n) := by
  intro h
  obtain ⟨n, hn⟩ := (h (-1) 0 subset_rfl).exists
  have hh := hn (show (-1 : ℝ) ∈ Icc (-1) 0 by norm_num)
  exact lt_irrefl _ hh.1

/-- The comparison of a source pair with the limit pair at any radius, with the missing time
`-1` as the only exceptional time. -/
def endpointComparison (n : ℕ) {r : ℝ} (hr : 0 < r) :
    endpointCorrespondence.AdmissibleComparison (some n) none (endpointPair (some n)).conjugate
      (endpointPair none).conjugate ∅ r where
  positive := hr
  exceptional := {-1}
  measurable_exceptional := (measurableSet_singleton (-1)).nullMeasurableSet
  exceptional_subset := by rintro t rfl; norm_num [endpointAmbient]
  retained := empty_subset _
  defined t ht := ⟨⟨lt_of_le_of_ne ht.1.1 (Ne.symm ht.2), ht.1.2⟩, ht.1⟩
  coupling _ := Measure.dirac (PUnit.unit, PUnit.unit)
  isCoupling _ := ⟨Measure.map_dirac' measurable_fst _, Measure.map_dirac' measurable_snd _⟩
  volume_le := by simp
  kernel_cost_le s t hst := by
    have hzero (p : PUnit × PUnit) : endpointCorrespondence.kernelTransportCost (some n) none
        ⟨s, ⟨lt_of_le_of_ne s.2.1.1 (Ne.symm s.2.2), s.2.1.2⟩, s.2.1⟩
        ⟨t, ⟨lt_of_le_of_ne t.2.1.1 (Ne.symm t.2.2), t.2.1.2⟩, t.2.1⟩ hst p = 0 := by
      rcases p with ⟨⟨⟩, ⟨⟩⟩
      unfold Correspondence.kernelTransportCost
      let : SecondCountableTopology (endpointCorrespondence.Space ⟨s, s.2.1⟩) := by
        change SecondCountableTopology PUnit
        infer_instance
      exact wassersteinOnePrimal_self _
    calc
      _ = ∫⁻ _ : PUnit × PUnit, (0 : ℝ≥0∞) ∂Measure.dirac (PUnit.unit, PUnit.unit) :=
        lintegral_congr hzero
      _ = 0 := lintegral_zero
      _ ≤ _ := zero_le

/-- Every within-distance of a source pair from the limit pair vanishes. -/
theorem fDistanceWithin_endpoint_eq_zero (n : ℕ) :
    endpointCorrespondence.fDistanceWithin (some n) none (endpointPair (some n)).conjugate
      (endpointPair none).conjugate ∅ = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  rw [zero_add]
  exact (Correspondence.fDistanceWithin_le_of_comparison
    (endpointComparison n (r := ε) (by exact_mod_cast hε))).trans_eq (by simp)

/-- **Whole-domain convergence** (journal Definition 6.1). -/
theorem endpoint_convergesWithin : ConvergesWithin endpointPair endpointCorrespondence ∅ := by
  refine ⟨by simp [endpointDomain], Filter.Eventually.of_forall fun _ => empty_subset _, ?_⟩
  simpa only [fDistanceWithin_endpoint_eq_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))

/-- **Convergence on compact time-intervals fails.** -/
theorem not_endpoint_convergesWithinOnCompacts :
    ¬ ConvergesWithinOnCompacts endpointPair endpointCorrespondence ∅ := by
  intro h
  exact not_eventually_Icc_subset fun a b hab => ((h a b hab).2.1.mono fun _ hn => hn.1)

/-- All flows are `0`-concentrated. -/
theorem endpoint_isHConcentrated (o : Option ℕ) : (endpointPair o).flow.IsHConcentrated 0 :=
  onePoint_isHConcentrated (endpointDomain o) 0

/-- **The tangent flow.** The one-point pair over `(-∞, 0]` is a tangent flow of the limit pair
at its point at time `0` along the scales `k + 1` (journal Definition 6.22 for the pair of the
past over the AMBIENT limit interval). -/
theorem endpoint_isTangentFlowAlong :
    (endpointPair none).IsTangentFlowAlong ⟨0, zero_mem_endpointPair_times none⟩ PUnit.unit
      pointPastPair rationalGapScale := by
  have hP : ∀ t, Subsingleton ((endpointPair none).flow.Slice t) := fun _ =>
    inferInstanceAs (Subsingleton PUnit)
  refine ⟨⟨mem_Iic.mpr le_rfl, inferInstanceAs (Subsingleton PUnit)⟩, ?_, ?_⟩
  · intro T _
    refine tendsto_const_nhds.congr fun k => ?_
    change 0 = MetricFlowPair.fDistance _ _ ∅
    refine (fDistance_eq_zero_of_subsingleton _ _ (fun t => ?_) fun _ => ?_).symm
    · exact subsingleton_parabolicRescale_slice _ (subsingleton_pointedPast_slice _ hP _ _) _ _
        ⟨t, t.2.2⟩
    · exact inferInstanceAs (Subsingleton PUnit)
  · intro T _
    apply tendsto_volume_diff_pastWindow
    filter_upwards [tendsto_rationalGapScale.eventually (eventually_ge_atTop (max T 1))]
      with k hk s hs
    have hc : (0 : ℝ) < (rationalGapScale k : ℝ) ^ 2 := sq_scale_pos
    have hT : T ≤ (rationalGapScale k : ℝ) := (le_max_left _ _).trans hk
    have h1 : 1 ≤ (rationalGapScale k : ℝ) := (le_max_right _ _).trans hk
    have hsq : T ≤ (rationalGapScale k : ℝ) ^ 2 := by nlinarith
    have hdiv : T / (rationalGapScale k : ℝ) ^ 2 ≤ 1 := (div_le_one hc).2 hsq
    exact ⟨⟨by linarith [hs.1], hs.2⟩, hs.2⟩

/-- The same tangent flow of the limit METRIC FLOW over its actual times. -/
theorem endpoint_flow_isTangentFlowAlong :
    (endpointPair none).flow.IsTangentFlowAlong ⟨0, zero_mem_endpointPair_times none⟩ PUnit.unit
      pointPastPair rationalGapScale :=
  isTangentFlowAlong_iff.mp endpoint_isTangentFlowAlong

/-- **Every source hypothesis of journal Theorem 6.24 holds, without the compact window**:
whole-domain convergence, interval ambient domains, uniform `0`-concentration, the actual time
`0` of every pair, a tangent flow of the limit flow along scales tending to infinity; while the
compact interval `[-1, 0]` of the limit interval never lies in the source intervals. -/
theorem endpoint_source_hypotheses :
    ConvergesWithin endpointPair endpointCorrespondence ∅ ∧
    (∀ o, (endpointDomain o).OrdConnected) ∧
    (∀ o, (endpointPair o).flow.IsHConcentrated 0) ∧
    (∀ o, (0 : ℝ) ∈ (endpointPair o).times) ∧
    (endpointPair none).flow.IsTangentFlowAlong ⟨0, zero_mem_endpointPair_times none⟩ PUnit.unit
      pointPastPair rationalGapScale ∧
    Tendsto (fun k => (rationalGapScale k : ℝ)) atTop atTop ∧
    ¬ (∀ a b : ℝ, Icc a b ⊆ endpointDomain none →
      ∀ᶠ n in atTop, Icc a b ⊆ endpointDomain (some n)) :=
  ⟨endpoint_convergesWithin, ordConnected_endpointDomain, endpoint_isHConcentrated,
    zero_mem_endpointPair_times, endpoint_flow_isTangentFlowAlong, tendsto_rationalGapScale,
    not_eventually_Icc_subset⟩

/-- The closed hull of the open past of `0` in the limit interval is `[-1, 0)`. -/
theorem endpointDomain_inter_Iio : endpointDomain none ∩ Iio 0 = Ico (-1) 0 := by
  ext s
  change (s ∈ Icc (-1 : ℝ) 0 ∧ s < 0) ↔ s ∈ Ico (-1 : ℝ) 0
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩⟩

/-- The interior part of the open past of `0` in the limit interval is `(-1, 0)`. -/
theorem interior_endpointDomain_inter_Iio :
    interior (endpointDomain none) ∩ Iio 0 = Ioo (-1) 0 := by
  change interior (Icc (-1 : ℝ) 0) ∩ Iio 0 = Ioo (-1) 0
  rw [interior_Icc]
  exact inter_eq_left.mpr Ioo_subset_Iio_self

/-- **The closed hull and its interior part differ by exactly the missing endpoint `-1`**, a null
set. -/
theorem endpoint_hull_sdiff :
    (endpointDomain none ∩ Iio 0) \ (interior (endpointDomain none) ∩ Iio 0) = {-1} ∧
      volume ((endpointDomain none ∩ Iio 0) \ (interior (endpointDomain none) ∩ Iio 0)) = 0 := by
  refine ⟨?_, (ordConnected_endpointDomain none).measure_inter_Iio_diff_interior volume 0⟩
  rw [endpointDomain_inter_Iio, interior_endpointDomain_inter_Iio]
  exact Ico_sdiff_Ioo_same (by norm_num)

/-- **The repaired journal Theorem 6.24 applies to the receiving fixture**, from whole-domain
convergence with exactly the source hypotheses: there are points of the source slices at `0`
converging to the limit point within the trivial correspondence on the compact intervals of the
closed hull `[-1, 0)` of the open past, including the intervals `[-1, b]` that reach the endpoint
`-1` missing from every source, indices `κ n → ∞`, and one complete separable correspondence over
`(-∞, 0]` in which the rescaled pairs of the past of the sources converge to the tangent flow on
compact time-intervals. -/
theorem endpoint_tangentFlowLimit :
    ∃ xs : ∀ o, (endpointPair o).flow.Slice ⟨0, zero_mem_endpointPair_times o⟩,
      xs none = PUnit.unit ∧
      endpointCorrespondence.PointConvergesWithinIn
        (fun o => ⟨0, zero_mem_endpointPair_times o⟩) xs ∅ (Ico (-1) 0) ∧
      ∃ κ : ℕ → ℕ, Tendsto κ atTop atTop ∧
        ∃ D : Correspondence.{0, 0} (fun o => (rescaledPairFamily
            (fun n => (endpointPair (some n)).pointedPast
              ⟨0, zero_mem_endpointPair_times (some n)⟩ (xs (some n))) 0 pointPastPair
            (fun n => rationalGapScale (κ n)) o).flow) (Iic 0),
          (∀ s, CompleteSpace (D.Space s)) ∧ (∀ s, TopologicalSpace.SeparableSpace (D.Space s)) ∧
          D.times none = pointPastPair.times ∧
          ConvergesWithinOnCompacts (rescaledPairFamily
            (fun n => (endpointPair (some n)).pointedPast
              ⟨0, zero_mem_endpointPair_times (some n)⟩ (xs (some n))) 0 pointPastPair
            (fun n => rationalGapScale (κ n))) D ∅ := by
  obtain ⟨xs, hxs, hpt, hrest⟩ :=
    endpoint_convergesWithin.exists_convergesWithinOnCompacts_tangentFlow_of_flow
      ordConnected_endpointDomain (H := 0) endpoint_isHConcentrated zero_mem_endpointPair_times
      endpoint_flow_isTangentFlowAlong
  exact ⟨xs, hxs, hpt.mono endpointDomain_inter_Iio.symm.subset, hrest⟩

/-- **Every choice of points converges on the closed hull.** The slices of the receiving fixture
are points, so for EVERY choice of points of the slices at `0` the point convergence of journal
Definition 6.10 holds on the compact intervals of the closed hull `[-1, 0] ∩ (-∞, 0)`, although
the endpoint `-1` is missing from every source. -/
theorem endpoint_pointConvergesWithinIn
    (xs : ∀ o, (endpointPair o).flow.Slice ⟨0, zero_mem_endpointPair_times o⟩) :
    endpointCorrespondence.PointConvergesWithinIn (fun o => ⟨0, zero_mem_endpointPair_times o⟩)
      xs ∅ (endpointDomain none ∩ Iio 0) := by
  obtain ⟨ys, -, hpt, -⟩ := endpoint_tangentFlowLimit
  have hxy : xs = ys := funext fun o =>
    @Subsingleton.elim _ (inferInstanceAs (Subsingleton PUnit)) (xs o) (ys o)
  rw [hxy, endpointDomain_inter_Iio]
  exact hpt

/-- **Both hulls in the endpoint example.** For main's receiving fixture, the closed hull
`[-1, 0] ∩ (-∞, 0)` of the open past differs from its interior part `interior [-1, 0] ∩ (-∞, 0)`
by exactly the missing endpoint `-1`, a null set, so the two hulls agree almost everywhere; and
every choice of points converges on the compact intervals of both hulls. -/
theorem endpoint_hulls :
    (endpointDomain none ∩ Iio 0) \ (interior (endpointDomain none) ∩ Iio 0) = {-1} ∧
    volume ((endpointDomain none ∩ Iio 0) \ (interior (endpointDomain none) ∩ Iio 0)) = 0 ∧
    interior (endpointDomain none) ∩ Iio 0 =ᵐ[volume] endpointDomain none ∩ Iio 0 ∧
    ∀ xs : ∀ o, (endpointPair o).flow.Slice ⟨0, zero_mem_endpointPair_times o⟩,
      endpointCorrespondence.PointConvergesWithinIn (fun o => ⟨0, zero_mem_endpointPair_times o⟩)
        xs ∅ (endpointDomain none ∩ Iio 0) ∧
      endpointCorrespondence.PointConvergesWithinIn (fun o => ⟨0, zero_mem_endpointPair_times o⟩)
        xs ∅ (interior (endpointDomain none) ∩ Iio 0) :=
  ⟨endpoint_hull_sdiff.1, endpoint_hull_sdiff.2,
    (ordConnected_endpointDomain none).interior_inter_Iio_ae_eq volume 0, fun xs =>
      ⟨endpoint_pointConvergesWithinIn xs, (endpoint_pointConvergesWithinIn xs).mono
        (inter_subset_inter_left _ interior_subset)⟩⟩

end Bamler.MetricFlowPair.WholeDomainEndpoint
