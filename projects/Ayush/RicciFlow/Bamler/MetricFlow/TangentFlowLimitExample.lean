/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.TangentFlowLimit
import RicciFlow.Bamler.MetricFlow.CorrespondenceConstant
import RicciFlow.Bamler.MetricFlow.PairIntrinsicIsometry
import RicciFlow.Bamler.MetricFlow.PairIntrinsicSelf
import RicciFlow.Bamler.MetricFlow.CollapseExample
/-! # Tangent flows of a limit whose actual times contain no interval
A consumer of journal Theorem 6.24
(`ConvergesWithinOnCompacts.exists_convergesWithinOnCompacts_tangentFlow`). The one-point metric
flow pair over the ambient interval `(-∞, 0]` whose ACTUAL times are `(-∞, 0]` minus the negative
rationals (a countable dense set) is a metric flow pair: its missing times are null. The constant
sequence of this pair converges to it on compact time-intervals within the trivial
correspondence, all flows are `0`-concentrated, `0` is an actual time of every pair, and the
one-point pair over `(-∞, 0]` is a tangent flow of the limit pair at its point at time `0` along
the scales `k + 1 → ∞`. So every hypothesis of the repaired journal Theorem 6.24 holds, while the
actual times contain no nondegenerate interval, so the whole ACTUAL windows required by the
retired engine `exists_convergesWithinOnCompacts_tangentFlow_of_actual_windows` (deprecated since
2026-11-01 in favour of `exists_convergesWithinOnCompacts_tangentFlow_of_flow`) do not exist.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure Set Filter
open scoped ENNReal NNReal Topology
universe u
noncomputable section

namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence

section Subsingleton

/-- Two probability measures on a subsingleton space agree. -/
theorem measure_eq_of_subsingleton {α : Type*} [MeasurableSpace α] (hα : Subsingleton α)
    {μ ν : Measure α} (hμ : IsProbabilityMeasure μ) (hν : IsProbabilityMeasure ν) : μ = ν := by
  ext s _
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · have hs : s = univ := eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
    rw [hs, measure_univ, measure_univ]

/-- The image of a probability measure in a subsingleton space is any probability measure
there. -/
theorem map_eq_of_subsingleton {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (hβ : Subsingleton β) (f : α → β) {μ : Measure α} {ν : Measure β}
    (hμ : IsProbabilityMeasure μ) (hν : IsProbabilityMeasure ν) : μ.map f = ν :=
  measure_eq_of_subsingleton hβ inferInstance hν

/-- Probability measures on a one-point metric space are at transport distance zero. -/
theorem wassersteinOnePrimal_eq_zero_of_subsingleton {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (hX : Subsingleton X) (μ ν : ProbabilityMeasure X) :
    wassersteinOnePrimal μ ν = 0 := by
  obtain ⟨x⟩ := μ.nonempty
  have hq : (Measure.dirac (x, x)).IsCoupling (μ : Measure X) (ν : Measure X) :=
    ⟨measure_eq_of_subsingleton hX inferInstance inferInstance,
      measure_eq_of_subsingleton hX inferInstance inferInstance⟩
  refine le_antisymm ((wassersteinOnePrimal_le_cost μ ν hq).trans_eq ?_) bot_le
  have h0 : (fun p : X × X => edist p.1 p.2) = fun _ => 0 :=
    funext fun p => by rw [Subsingleton.elim p.1 p.2, edist_self]
  rw [h0, lintegral_zero]

/-- In any correspondence, the kernel transport cost into a one-point ambient slice vanishes. -/
theorem _root_.Bamler.MetricFlow.Correspondence.kernelTransportCost_eq_zero_of_subsingleton
    {ι : Type*} {I : ι → Set ℝ} {F : ∀ k, MetricFlow.{u} (I k)} {A : Set ℝ}
    (C : Correspondence.{u, u} F A) (i j : ι) (s t : C.commonTimes i j) (hst : s ≤ t)
    (hs : Subsingleton (C.Space ⟨s, C.subset_ambient i s.2.1⟩))
    (p : (F i).Slice (C.leftTime i j t) × (F j).Slice (C.rightTime i j t)) :
    C.kernelTransportCost i j s t hst p = 0 :=
  wassersteinOnePrimal_eq_zero_of_subsingleton hs _ _

/-- The isometric equivalence of two one-point metric spaces. -/
def isometryEquivOfSubsingleton {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (hX : Subsingleton X) (hY : Subsingleton Y) (x : X) (y : Y) : X ≃ᵢ Y where
  toFun _ := y
  invFun _ := x
  left_inv a := Subsingleton.elim _ a
  right_inv b := Subsingleton.elim _ b
  isometry_toFun a b := by rw [Subsingleton.elim a b, edist_self, edist_self]

variable {W : Set ℝ}

/-- Two pairs over the same ambient time set whose actual slices are single points are
almost-always isometric, on their common actual times. -/
def aeIsometryOfSubsingleton (A B : MetricFlowPair.{u} W)
    (hA : ∀ t, Subsingleton (A.flow.Slice t)) (hB : ∀ t, Subsingleton (B.flow.Slice t)) :
    AEIsometry A B where
  times := A.times ∩ B.times
  subset_left := inter_subset_left
  subset_right := inter_subset_right
  null_left := by
    refine measure_mono_null (fun t ht => ?_) B.null_compl
    exact ⟨A.subset ht.1, fun h => ht.2 ⟨ht.1, h⟩⟩
  null_right := by
    refine measure_mono_null (fun t ht => ?_) A.null_compl
    exact ⟨B.subset ht.1, fun h => ht.2 ⟨h, ht.1⟩⟩
  iso :=
    { slice := fun t => isometryEquivOfSubsingleton (hA ⟨t, t.2.1⟩) (hB ⟨t, t.2.2⟩)
        (Classical.choice (A.nonempty_slice ⟨t, t.2.1⟩))
        (Classical.choice (B.nonempty_slice ⟨t, t.2.2⟩))
      map_kernel := fun s _ _ _ => by
        refine map_eq_of_subsingleton ?_ _ ?_ ?_
        · exact hB ⟨s, s.2.2⟩
        all_goals infer_instance }
  map_probability t := by
    refine map_eq_of_subsingleton ?_ _ ?_ ?_
    · exact hB ⟨t, t.2.2⟩
    · exact (A.conjugate.probability ⟨t, t.2.1⟩).2
    · exact (B.conjugate.probability ⟨t, t.2.2⟩).2

/-- Two pairs over the same ambient time set whose actual slices are single points are at
intrinsic distance zero. -/
theorem fDistance_eq_zero_of_subsingleton (A B : MetricFlowPair.{u} W)
    (hA : ∀ t, Subsingleton (A.flow.Slice t)) (hB : ∀ t, Subsingleton (B.flow.Slice t)) :
    fDistance A B ∅ = 0 :=
  ((aeIsometryOfSubsingleton A B hA hB).fDistance_eq_left (empty_subset _) B).trans
    (fDistance_self B (empty_subset _))

end Subsingleton

section Slices

/-- If every slice of a flow is a single point, so is every slice of its rescalings. -/
theorem subsingleton_parabolicRescale_slice {I : Set ℝ} (F : MetricFlow.{u} I)
    (h : ∀ t, Subsingleton (F.Slice t)) (c : ℝ≥0) [NeZero c] (t₀ : ℝ)
    (t : parabolicTimes I c t₀) : Subsingleton ((F.parabolicRescale c t₀).Slice t) :=
  @Function.Injective.subsingleton _ _ _ (F.parabolicRescaleEquiv c t₀ t).symm.injective (h _)

/-- If every slice of a pair is a single point, so is every slice of the pair of the past of
any of its points. -/
theorem subsingleton_pointedPast_slice {I : Set ℝ} (P : MetricFlowPair.{u} I)
    (h : ∀ t, Subsingleton (P.flow.Slice t)) (t₀ : P.times) (x₀ : P.flow.Slice t₀)
    (t : (P.pointedPast t₀ x₀).times) : Subsingleton ((P.pointedPast t₀ x₀).flow.Slice t) :=
  @Function.Injective.subsingleton _ _ _ (P.flow.supportFlow_isometry ⟨t, t.2.1⟩).injective
    (h _)

end Slices

section RationalGap

/-- The negative rational times. -/
def negRationals : Set ℝ := {x | ∃ q : ℚ, (q : ℝ) = x ∧ x < 0}

theorem volume_negRationals : volume negRationals = 0 := by
  refine Set.Countable.measure_zero (Set.Countable.mono (fun x hx => ?_)
    (countable_range ((↑) : ℚ → ℝ))) volume
  obtain ⟨q, hq, _⟩ := hx
  exact ⟨q, hq⟩

/-- The actual times of the example: the past half-line minus the negative rationals. -/
def rationalGapTimes : Set ℝ := Iic 0 \ negRationals

theorem zero_mem_rationalGapTimes : (0 : ℝ) ∈ rationalGapTimes :=
  ⟨mem_Iic.mpr le_rfl, fun ⟨_, _, h⟩ => lt_irrefl _ h⟩

/-- The actual times of the example contain no nondegenerate interval. -/
theorem not_Icc_subset_rationalGapTimes {a b : ℝ} (hab : a < b) :
    ¬ Icc a b ⊆ rationalGapTimes := by
  intro h
  rcases lt_or_ge a 0 with ha | ha
  · obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (lt_min hab ha)
    have hq : (q : ℝ) ∈ Icc a b := ⟨hq₁.le, hq₂.le.trans (min_le_left _ _)⟩
    exact (h hq).2 ⟨q, rfl, hq₂.trans_le (min_le_right _ _)⟩
  · exact not_le.mpr (ha.trans_lt hab) (h ⟨hab.le, le_rfl⟩).1

/-- The one-point metric flow over a time set. -/
abbrev pointFlow (S : Set ℝ) : MetricFlow.{0} S := instantCollapse S PUnit.{1} PUnit.unit

/-- The point mass on a slice of the one-point flow. -/
def pointProbability (S : Set ℝ) (t : S) : ProbabilityMeasure ((pointFlow S).Slice t) :=
  ⟨Measure.dirac PUnit.unit, inferInstance⟩

/-- The point-mass conjugate heat flow of the one-point flow. -/
def pointConjugate (S : Set ℝ) : (pointFlow S).ConjugateHeatFlow where
  probability := pointProbability S
  reproduction _ _ _ := by
    refine measure_eq_of_subsingleton (inferInstanceAs (Subsingleton PUnit.{1})) ?_ ?_ <;>
      infer_instance

theorem pointConjugate_support (S : Set ℝ) (t : S) :
    ((pointConjugate S).probability t : Measure ((pointFlow S).Slice t)).support = univ := by
  refine eq_univ_of_forall fun y => ?_
  rw [Measure.mem_support_iff_forall]
  intro U hU
  change 0 < Measure.dirac PUnit.unit U
  rw [Measure.dirac_apply_of_mem (Subsingleton.elim y PUnit.unit ▸ mem_of_mem_nhds hU)]
  exact zero_lt_one

/-- The example limit pair: the one-point flow over the ambient past half-line, defined at every
time except the negative rationals. -/
abbrev rationalGapPair : MetricFlowPair.{0} (Iic (0 : ℝ)) where
  times := rationalGapTimes
  subset := sdiff_subset
  null_compl := by
    refine measure_mono_null (fun t ht => ?_) volume_negRationals
    exact not_not.mp fun h => ht.2 ⟨ht.1, h⟩
  flow := pointFlow rationalGapTimes
  conjugate := pointConjugate rationalGapTimes
  fullSupport := pointConjugate_support rationalGapTimes

/-- The tangent flow of the example: the one-point pair over `(-∞, 0]`, defined at every time. -/
abbrev pointPastPair : MetricFlowPair.{0} (Iic (0 : ℝ)) :=
  ofConjugateHeatFlow (pointFlow (Iic 0)) (pointConjugate (Iic 0)) (pointConjugate_support (Iic 0))

/-- The constant sequence of the example pair. -/
abbrev rationalGapFamily : Option ℕ → MetricFlowPair.{0} (Iic (0 : ℝ)) := fun _ => rationalGapPair

/-- The trivial correspondence of the constant sequence. -/
abbrev rationalGapCorrespondence :
    Correspondence.{0, 0} (fun o => (rationalGapFamily o).flow) rationalGapTimes :=
  constant (pointFlow rationalGapTimes) (Option ℕ)

/-- The scales `k + 1`. -/
def rationalGapScale (k : ℕ) : ℝ≥0 := (k : ℝ≥0) + 1

instance (k : ℕ) : NeZero (rationalGapScale k) :=
  ⟨by unfold rationalGapScale; positivity⟩

theorem tendsto_rationalGapScale :
    Tendsto (fun k => (rationalGapScale k : ℝ)) atTop atTop := by
  simp only [rationalGapScale, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
  exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

/-- The time `0`, an actual time of the example pair. -/
abbrev rationalGapZero : rationalGapPair.times := ⟨0, zero_mem_rationalGapTimes⟩

/-- **The old hypothesis fails.** For the example limit pair, no window `[0 - T/λ_k², 0]` of
ACTUAL times exists at any scale, so the retired engine with whole actual windows does not
apply. -/
theorem rationalGap_not_actual_windows :
    ¬ ∀ T : ℝ, 0 < T → ∀ᶠ k in atTop,
      Icc ((0 : ℝ) - T / (rationalGapScale k : ℝ) ^ 2) 0 ⊆ (rationalGapFamily none).times := by
  intro h
  obtain ⟨k, hk⟩ := (h 1 one_pos).exists
  have hc : (0 : ℝ) < (rationalGapScale k : ℝ) ^ 2 := sq_scale_pos
  exact not_Icc_subset_rationalGapTimes (sub_lt_self 0 (div_pos one_pos hc)) hk

/-- The constant sequence converges to the example pair on compact time-intervals within the
trivial correspondence. -/
theorem rationalGap_convergesWithinOnCompacts :
    ConvergesWithinOnCompacts rationalGapFamily rationalGapCorrespondence ∅ := by
  intro a b hab
  refine ⟨measure_mono_null (sdiff_subset_sdiff_left hab) rationalGapPair.null_compl,
    Eventually.of_forall fun _ => ⟨hab, fun _ ht => absurd ht.1 (notMem_empty _)⟩,
    tendsto_const_nhds.congr fun n => ?_⟩
  set C' := rationalGapCorrespondence.restrictTime
    (inter_subset_left : rationalGapTimes ∩ Icc a b ⊆ rationalGapTimes)
  refine (le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le).symm
  rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
  have hsub (s : ↥(rationalGapTimes ∩ Icc a b)) : Subsingleton (C'.Space s) :=
    inferInstanceAs (Subsingleton PUnit.{1})
  let D : C'.AdmissibleComparison (some n) none (rationalGapFamily (some n)).conjugate
      (rationalGapFamily none).conjugate (∅ ∩ Icc a b) (ε : ℝ) :=
    { positive := NNReal.coe_pos.mpr hε
      exceptional := ∅
      measurable_exceptional := nullMeasurableSet_empty
      exceptional_subset := empty_subset _
      retained := fun _ ht => absurd ht.1 (notMem_empty _)
      defined := fun _ ht => ⟨⟨ht.1.1, ht.1⟩, ⟨ht.1.1, ht.1⟩⟩
      coupling := fun _ => Measure.dirac (PUnit.unit, PUnit.unit)
      isCoupling := fun _ =>
        ⟨measure_eq_of_subsingleton (inferInstanceAs (Subsingleton PUnit.{1})) inferInstance
          inferInstance, measure_eq_of_subsingleton (inferInstanceAs (Subsingleton PUnit.{1}))
          inferInstance inferInstance⟩
      volume_le := by rw [measure_empty]; exact zero_le
      kernel_cost_le := fun _ _ hst => by
        rw [lintegral_congr fun p => C'.kernelTransportCost_eq_zero_of_subsingleton _ _ _ _ hst
          (hsub _) p, lintegral_zero]
        exact zero_le }
  exact MetricFlow.Correspondence.fDistanceWithin_le_of_comparison D

/-- **The one-point pair over `(-∞, 0]` is a tangent flow of the example limit pair** at its
point at time `0`, along the scales `k + 1`, in the sense of journal Definition 6.22 for the pair
of the past over the AMBIENT interval. -/
theorem rationalGap_isTangentFlowAlong :
    rationalGapPair.IsTangentFlowAlong rationalGapZero PUnit.unit pointPastPair
      rationalGapScale := by
  have hP : ∀ t, Subsingleton (rationalGapPair.flow.Slice t) := fun _ =>
    inferInstanceAs (Subsingleton PUnit.{1})
  refine ⟨⟨mem_Iic.mpr le_rfl, inferInstanceAs (Subsingleton PUnit.{1})⟩, fun T _ => ?_,
    fun T _ => tendsto_volume_diff_pastWindow (Eventually.of_forall fun _ _ hs => ⟨hs.2, hs.2⟩)⟩
  refine tendsto_const_nhds.congr fun k => ?_
  change 0 = fDistance _ _ ∅
  refine (fDistance_eq_zero_of_subsingleton _ _ (fun t => ?_) fun _ => ?_).symm
  · exact subsingleton_parabolicRescale_slice _ (subsingleton_pointedPast_slice _ hP _ _) _ _
      ⟨t, t.2.2⟩
  · exact inferInstanceAs (Subsingleton PUnit.{1})

/-- The one-point pair over `(-∞, 0]` is a tangent flow (at a point, `λ_k → ∞`) of the example
limit pair. -/
theorem rationalGap_isTangentFlowAt :
    rationalGapPair.IsTangentFlowAt rationalGapZero PUnit.unit pointPastPair :=
  rationalGap_isTangentFlowAlong.isTangentFlowAt tendsto_rationalGapScale

/-- **The repaired journal Theorem 6.24 applies to the example**, whose limit actual times are
the past half-line minus the negative rationals: every hypothesis holds, although no window of
actual times exists (`rationalGap_not_actual_windows`). The conclusion: points converging to the
limit point, indices `κ n → ∞`, and one complete separable correspondence over `(-∞, 0]` in which
the rescaled pairs of the past over the AMBIENT intervals converge to the tangent flow on compact
time-intervals. -/
theorem rationalGap_tangentFlowLimit :
    ∃ xs : ∀ o, (rationalGapFamily o).flow.Slice ⟨0, zero_mem_rationalGapTimes⟩,
      xs none = PUnit.unit ∧
      rationalGapCorrespondence.PointConvergesWithinIn (fun _ => ⟨0, zero_mem_rationalGapTimes⟩)
        xs ∅ (Iic 0 ∩ Iio 0) ∧
      ∃ κ : ℕ → ℕ, Tendsto κ atTop atTop ∧
        Tendsto (fun n => (rationalGapScale (κ n) : ℝ)) atTop atTop ∧
        ∃ D : Correspondence.{0, 0} (fun o => (rescaledPairFamily
            (fun n => (rationalGapFamily (some n)).pointedPast ⟨0, zero_mem_rationalGapTimes⟩
              (xs (some n))) 0 pointPastPair (fun n => rationalGapScale (κ n)) o).flow) (Iic 0),
          (∀ s, CompleteSpace (D.Space s)) ∧ (∀ s, TopologicalSpace.SeparableSpace (D.Space s)) ∧
          D.times none = pointPastPair.times ∧
          ConvergesWithinOnCompacts (rescaledPairFamily
            (fun n => (rationalGapFamily (some n)).pointedPast ⟨0, zero_mem_rationalGapTimes⟩
              (xs (some n))) 0 pointPastPair (fun n => rationalGapScale (κ n))) D ∅ :=
  rationalGap_convergesWithinOnCompacts.exists_convergesWithinOnCompacts_tangentFlowAt
    (ordConnected_Iic : (Iic (0 : ℝ)).OrdConnected) (H := 0)
    (fun _ => instantCollapse_isHConcentrated _ _ _) (fun _ => zero_mem_rationalGapTimes)
    rationalGap_isTangentFlowAlong tendsto_rationalGapScale

end RationalGap

end Bamler.MetricFlowPair
