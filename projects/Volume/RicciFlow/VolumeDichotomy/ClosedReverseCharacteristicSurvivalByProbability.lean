/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicCutoffMass

/-! # Reverse survival from the probability of the physical time slices -/
noncomputable section
open Set Filter Bundle DifferentialGeometry MeasureTheory Function
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]


/-- Once almost every source point reaches the target and its surviving mass is dominated
by the target probability, the maximal characteristic transports the whole probability.
Almost every target point then survives the reverse time and recovers the source measure. -/
theorem maximal_characteristic_reverse_survival_of_probability
    (Z : (p : M) → TangentSpace I p)
    (smooth : ContMDiff I I.tangent ∞ (fun p => (⟨p, Z p⟩ : TangentBundle I M)))
    (μ ν : Measure M) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (r : ℝ)
    (alive : ∀ᵐ x ∂μ, r ∈ maximalIntegralCurveInterval Z x)
    (dom : (μ.restrict {x | r ∈ maximalIntegralCurveInterval Z x}).map
      (fun x => maximalIntegralCurve Z x r) ≤ ν) :
    μ.map (fun x => maximalIntegralCurve Z x r) = ν ∧
      (∀ᵐ y ∂ν, -r ∈ maximalIntegralCurveInterval Z y) ∧
      ν.map (fun y => maximalIntegralCurve Z y (-r)) = μ := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let Φ (s : ℝ) (x : M) := maximalIntegralCurve Z x s
  have meas (s : ℝ) : Measurable (Φ s) :=
    (measurable_maximal_characteristic Z smooth).comp (measurable_id.prodMk measurable_const)
  have : IsProbabilityMeasure (μ.map (Φ r)) :=
    (Measure.isProbabilityMeasure_map_iff (meas r).aemeasurable).mpr inferInstance
  have whole : μ.restrict {x | r ∈ maximalIntegralCurveInterval Z x} = μ :=
    Measure.restrict_eq_self_of_ae_mem alive
  rw [whole] at dom
  have law : μ.map (Φ r) = ν := Measure.eq_of_le_of_isProbabilityMeasure dom
  have h1 := smooth.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have back (x : M) (ok : r ∈ maximalIntegralCurveInterval Z x) :
      -r ∈ maximalIntegralCurveInterval Z (Φ r x) ∧ Φ (-r) (Φ r x) = x := by
    have zero := zero_mem_maximalIntegralCurveInterval (h1 x)
    have admit : r + -r ∈ maximalIntegralCurveInterval Z x := by simpa using zero
    refine ⟨(TauCeti.mem_maximalIntegralCurveInterval_maximalIntegralCurve_iff h1 ok).mpr admit, ?_⟩
    exact ((TauCeti.maximalIntegralCurve_add h1 ok admit).symm.trans
      (congrArg (maximalIntegralCurve Z x) (add_neg_cancel r))).trans
        (maximalIntegralCurve_zero zero)
  refine ⟨law, ?_, ?_⟩
  · rw [← law]
    have measurable : MeasurableSet {y | -r ∈ maximalIntegralCurveInterval Z y} :=
      ((TauCeti.isOpen_maximalIntegralCurveFlowDomain h1).preimage
        (continuous_id.prodMk (continuous_const (y := -r)))).measurableSet
    exact (ae_map_iff (meas r).aemeasurable measurable).mpr (alive.mono fun x hx => (back x hx).1)
  · rw [← law, Measure.map_map (meas (-r)) (meas r)]
    exact (Measure.map_congr (g := id) (alive.mono fun x hx => (back x hx).2)).trans Measure.map_id

/-- For a family of strict-negative probability slices, backward survival for each pair
of times suffices for one full-measure set on each slice whose physical trajectories
reach every negative time, in either direction. Both endpoint measures are the given ones. -/
theorem maximal_characteristics_all_negative_times_of_backward_survival
    (Z : (p : M) → TangentSpace I p)
    (smooth : ContMDiff I I.tangent ∞ (fun p => (⟨p, Z p⟩ : TangentBundle I M)))
    (ν : Iio (0 : ℝ) → Measure M) [∀ t, IsProbabilityMeasure (ν t)]
    (survive : ∀ s t : Iio (0 : ℝ), s ≤ t →
      ∀ᵐ x ∂ν t, (s : ℝ) - t ∈ maximalIntegralCurveInterval Z x)
    (dom : ∀ s t : Iio (0 : ℝ), s ≤ t →
      ((ν t).restrict {x | (s : ℝ) - t ∈ maximalIntegralCurveInterval Z x}).map
        (fun x => maximalIntegralCurve Z x ((s : ℝ) - t)) ≤ ν s) :
    (∀ s t : Iio (0 : ℝ), (ν t).map (fun x => maximalIntegralCurve Z x ((s : ℝ) - t)) = ν s) ∧
      ∀ t : Iio (0 : ℝ), ∀ᵐ x ∂ν t, ∀ s : Iio (0 : ℝ),
        (s : ℝ) - t ∈ maximalIntegralCurveInterval Z x := by
  have pair (s t : Iio (0 : ℝ)) :
      (ν t).map (fun x => maximalIntegralCurve Z x ((s : ℝ) - t)) = ν s ∧
        ∀ᵐ x ∂ν t, (s : ℝ) - t ∈ maximalIntegralCurveInterval Z x := by
    rcases le_total s t with st | ts
    · have alive := survive s t st
      exact ⟨(maximal_characteristic_reverse_survival_of_probability Z smooth
        (ν t) (ν s) _ alive (dom s t st)).1, alive⟩
    · obtain ⟨_,yes,law⟩ := maximal_characteristic_reverse_survival_of_probability Z smooth
        (ν s) (ν t) _ (survive t s ts) (dom t s ts)
      simpa only [neg_sub] using And.intro law yes
  refine ⟨fun s t => (pair s t).1, ?_⟩
  intro t
  let rat (q : {q : ℚ // (q : ℝ) < 0}) : Iio (0 : ℝ) := ⟨q.val, q.property⟩
  have countableTimes := ae_all_iff.mpr (fun q => (pair (rat q) t).2)
  filter_upwards [countableTimes] with x visits
  intro s
  obtain ⟨q, _, qs⟩ := exists_rat_btwn (sub_lt_self (s : ℝ) zero_lt_one)
  obtain ⟨p, sp, p0⟩ := exists_rat_btwn (show (s : ℝ) < 0 from s.property)
  exact ordConnected_maximalIntegralCurveInterval.out (visits ⟨q, qs.trans s.property⟩)
    (visits ⟨p, p0⟩) ⟨sub_le_sub_right qs.le _, sub_le_sub_right sp.le _⟩

end RicciFlow.VolumeDichotomy
