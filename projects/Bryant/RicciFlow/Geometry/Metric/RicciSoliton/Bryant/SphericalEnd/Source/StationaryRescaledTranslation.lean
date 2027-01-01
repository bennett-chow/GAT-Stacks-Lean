/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyRescaledPhase
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NestedPhysicalIsometry
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StationaryVariance
import RicciFlow.Bamler.MetricFlow.TangentFlowFullWindow

/-! # Time translation of pointed blowdowns of a stationary source -/
noncomputable section
open Set Filter Function MeasureTheory Topology TopologicalSpace Bamler
open Bamler.MetricFlow Bamler.MetricFlowPair
open scoped ENNReal NNReal Topology
universe u v
namespace BryantBlueprint.SphericalEnd
variable {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {F : MetricFlow.{v} (Iio (0 : ℝ))} (e : SliceCoordinates X F)
    {d : X → X → ℝ≥0∞} {sm : (X → ℝ) → Prop} {L : (X → ℝ) → X → ℝ}
    (he : IsGeometricPresentation e (fun _ => d) sm (fun _ => L))
    (hsup : ∀ t, F.sliceSupport t = univ)
    (b : Iio (0 : ℝ)) (x₀ : X) (c : ℝ≥0) [NeZero c]
local notation "R" => F.rescaledPointedPair b (e b x₀) c

omit [MeasurableSpace X] [BorelSpace X] in
/-- All normalized strict-past times occur for a stationary ancient source. -/
theorem stationaryRescaled_times : (R).times = Iio (0 : ℝ) := by
  ext u
  change u ∈ parabolicTimes (Iio 0 ∩ Iio (b : ℝ)) c (-((c : ℝ)^2*b)) ↔ u < 0
  rw [mem_shiftTimes]
  have hc := sq_scale_pos (c := c)
  constructor
  · intro h
    have hh : (b : ℝ)+u/(c : ℝ)^2 < b := h.2
    by_contra! hn
    linarith [div_nonneg hn hc.le]
  · intro h
    have hh : (b : ℝ)+u/(c : ℝ)^2 < b := add_lt_of_neg_right _ (div_neg_of_neg_of_pos h hc)
    exact ⟨hh.trans b.2,hh⟩

omit [MeasurableSpace X] [BorelSpace X] in
/-- Physical earlier time corresponding to a normalized slice. -/
theorem stationaryRescaled_physicalTime (s : (R).times) :
    (F.pointedPhysicalTime b (e b x₀) c s : ℝ) = (b : ℝ) + (s : ℝ)/(c : ℝ)^2 := by
  change ((s : ℝ) - -((c : ℝ)^2*(b : ℝ)))/(c : ℝ)^2 = _
  rw [sub_neg_eq_add,add_div,mul_div_cancel_left₀ _ (sq_scale_pos (c := c)).ne',add_comm]

/-- The entire preterminal spatial slice in stationary coordinates. -/
def stationaryRescaledEquiv (s : (R).times) : (R).flow.Slice s ≃ X :=
  Equiv.ofBijective (steadyPoint e b (e b x₀) c s) ⟨by
    intro x y h
    have hxy := (e _).symm.injective h
    apply edist_eq_zero.mp
    rw [F.edist_pointedPhysicalPoint, hxy, edist_self, mul_zero],
    (e _).symm.surjective.comp (F.surjective_pointedPhysicalPoint _ _ _ _ (hsup _))⟩

theorem stationaryRescaledEquiv_measurable (s : (R).times) :
    Measurable (stationaryRescaledEquiv e hsup b x₀ c s) :=
  (e _).symm.continuous.measurable.comp (F.measurable_pointedPhysicalPoint _ _ _ _)

include he in
omit [MeasurableSpace X] [BorelSpace X] in
/-- The scale-weighted stationary distance holds at every earlier time. -/
theorem stationaryRescaledEquiv_edist (s : (R).times) (x y : (R).flow.Slice s) :
    edist x y = (c : ℝ≥0∞) * d (stationaryRescaledEquiv e hsup b x₀ c s x)
      (stationaryRescaledEquiv e hsup b x₀ c s y) := by
  have h := he.distance (F.pointedPhysicalTime b (e b x₀) c s)
    (steadyPoint e b (e b x₀) c s x) (steadyPoint e b (e b x₀) c s y)
  simp only [steadyPoint,Homeomorph.apply_symm_apply] at h
  exact (F.edist_pointedPhysicalPoint _ _ _ _ _ _).trans (congrArg ((c : ℝ≥0∞) * ·) h)

/-- Transport of the distinguished row back to the stationary manifold. -/
theorem map_stationaryRescaledEquiv_probability (s : (R).times) :
    let a := F.pointedPhysicalTime b (e b x₀) c s
    ((R).conjugate.probability s : Measure _).map (stationaryRescaledEquiv e hsup b x₀ c s) =
      (backwardProbabilityIn e b x₀ ⟨a,F.pointedPhysicalTime_lt_pole _ _ _ _⟩ : Measure X) := by
  let a := F.pointedPhysicalTime b (e b x₀) c s
  let μ := ((R).conjugate.probability s).toMeasure
  change μ.map ((e a).symm ∘ F.pointedPhysicalPoint b (e b x₀) c s) = _
  rw [← Measure.map_map (e a).symm.continuous.measurable
    (F.measurable_pointedPhysicalPoint _ _ _ _)]
  exact congrArg (Measure.map (e a).symm) (F.map_pointedPhysicalPoint_probability _ _ _ _)

/-- Rebase the physical time origin while keeping the same stationary spatial coordinate. -/
def stationaryRescaledSliceIsometry (b' : Iio (0 : ℝ)) (u : (R).times)
    (v : (F.rescaledPointedPair b' (e b' x₀) c).times) :
    (R).flow.Slice u ≃ᵢ (F.rescaledPointedPair b' (e b' x₀) c).flow.Slice v where
  toEquiv := (stationaryRescaledEquiv e hsup b x₀ c u).trans
    (stationaryRescaledEquiv e hsup b' x₀ c v).symm
  isometry_toFun x y := by
    let j := stationaryRescaledEquiv e hsup b x₀ c u
    let k := stationaryRescaledEquiv e hsup b' x₀ c v
    change edist (k.symm (j x)) (k.symm (j y)) = edist x y
    rw [stationaryRescaledEquiv_edist e he hsup b' x₀ c v,
      stationaryRescaledEquiv_edist e he hsup b x₀ c u]
    simp only [← show k = stationaryRescaledEquiv e hsup b' x₀ c v from rfl,
      Equiv.apply_symm_apply]
    rfl

variable [MetrizableSpace X] [SigmaCompactSpace X]
    (hcut : ∀ (K U : Set X), IsCompact K → IsOpen U → K ⊆ U →
      ∃ φ : X → ℝ, sm φ ∧ Continuous φ ∧ HasCompactSupport φ ∧
        EqOn φ 1 K ∧ support φ ⊆ U ∧ ∀ x, φ x ∈ Icc 0 1)

include hcut in
/-- Time-rebased normalized distinguished probabilities, including their spatial centers. -/
theorem stationaryRescaledSliceIsometry_map_probability (b' : Iio (0 : ℝ)) (u : (R).times)
    (v : (F.rescaledPointedPair b' (e b' x₀) c).times) (huv : (u : ℝ) = v) :
    ((R).conjugate.probability u).toMeasure.map
      (stationaryRescaledSliceIsometry e he hsup b x₀ c b' u v) =
      ((F.rescaledPointedPair b' (e b' x₀) c).conjugate.probability v).toMeasure := by
  let : SecondCountableTopology X := (e b).isEmbedding.secondCountableTopology
  let J := stationaryRescaledSliceIsometry e he hsup b x₀ c b' u v
  let k := stationaryRescaledEquiv e hsup b' x₀ c v
  have hk : Measurable k := stationaryRescaledEquiv_measurable e hsup b' x₀ c v
  apply (hk.measurableEmbedding k.injective).map_injective
  rw [Measure.map_map hk J.continuous.measurable]
  have hcomp : k ∘ J = stationaryRescaledEquiv e hsup b x₀ c u := by
    funext x
    exact k.apply_symm_apply _
  rw [hcomp, map_stationaryRescaledEquiv_probability]
  change _ = Measure.map (stationaryRescaledEquiv e hsup b' x₀ c v) _
  rw [map_stationaryRescaledEquiv_probability]
  apply congrArg ProbabilityMeasure.toMeasure
  apply backwardProbabilityIn_eq_of_sub_eq he hcut
  rw [stationaryRescaled_physicalTime,stationaryRescaled_physicalTime,huv]
  ring

include hcut in
/-- Conditional kernel transport between recentered strict-past slices. The earlier
and later normalized times agree in the two rescalings; the absolute times differ
by the same translation. -/
theorem stationaryRescaledSliceIsometry_map_kernel (b' : Iio (0 : ℝ)) (s t : (R).times)
    (s' t' : (F.rescaledPointedPair b' (e b' x₀) c).times)
    (hs : (s : ℝ) = s') (ht : (t : ℝ) = t')
    (hst : s < t) (hst' : s' < t') (z : (R).flow.Slice t) :
    ((R).flow.kernel s t hst.le z).map (stationaryRescaledSliceIsometry e he hsup b x₀ c b' s s') =
      (F.rescaledPointedPair b' (e b' x₀) c).flow.kernel s' t' hst'.le
        (stationaryRescaledSliceIsometry e he hsup b x₀ c b' t t' z) := by
  let : SecondCountableTopology X := (e b).isEmbedding.secondCountableTopology
  let J := stationaryRescaledSliceIsometry e he hsup b x₀ c b' s s'
  let Jt := stationaryRescaledSliceIsometry e he hsup b x₀ c b' t t'
  let k := stationaryRescaledEquiv e hsup b' x₀ c s'
  have hk : Measurable k := stationaryRescaledEquiv_measurable e hsup b' x₀ c s'
  apply (hk.measurableEmbedding k.injective).map_injective
  rw [Measure.map_map hk J.continuous.measurable]
  have hcomp : k ∘ J = steadyPoint e b (e b x₀) c s := funext fun _ => k.apply_symm_apply _
  have hpos : steadyPoint e b' (e b' x₀) c t' (Jt z) = steadyPoint e b (e b x₀) c t z :=
    (stationaryRescaledEquiv e hsup b' x₀ c t').apply_symm_apply _
  rw [hcomp]
  change Measure.map _ _ = Measure.map (steadyPoint e b' (e b' x₀) c s') _
  rw [map_steadyPoint_kernel F e Subset.rfl b (e b x₀) c hst b.2.le z,
    map_steadyPoint_kernel F e Subset.rfl b' (e b' x₀) c hst' b'.2.le (Jt z),hpos]
  apply congrArg ProbabilityMeasure.toMeasure
  apply backwardProbabilityIn_eq_of_sub_eq he hcut
  change (F.pointedPhysicalTime b (e b x₀) c t : ℝ) - F.pointedPhysicalTime b (e b x₀) c s =
    (F.pointedPhysicalTime b' (e b' x₀) c t' : ℝ) - F.pointedPhysicalTime b' (e b' x₀) c s'
  rw [stationaryRescaled_physicalTime e b x₀ c t,stationaryRescaled_physicalTime e b x₀ c s,
    stationaryRescaled_physicalTime e b' x₀ c t',stationaryRescaled_physicalTime e b' x₀ c s',hs,ht]
  ring

end BryantBlueprint.SphericalEnd
