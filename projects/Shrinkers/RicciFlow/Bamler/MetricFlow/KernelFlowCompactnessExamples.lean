/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConjugateFlowHullKernel
import RicciFlow.Bamler.MetricFlow.PointedPastPair
import RicciFlow.Bamler.MetricFlow.SupportConcentration
import RicciFlow.Bamler.MetricFlow.CorrespondenceConstant
import RicciFlow.Bamler.MetricFlow.CorrespondenceDiagonal
import RicciFlow.Bamler.MetricFlow.ComparisonReindex
/-! # Journal Theorem 6.20 at a limit time that is not a time of the limit pair
In journal Theorem 6.20 the limit time `t∞` of the points is only required to lie in the limit
interval. The pointed past pair of journal Section 6.8 is defined at every time of its closed
past interval except the terminal one, so its terminal time is a limit time of this kind. The
constant sequence of a pointed past pair converges to it in the trivial correspondence on compact
time-intervals, and Theorem 6.20 applies to points of the pair at times tending to the terminal
time, in both its compact-interval and its hull form. For the one-point flow over `(-∞, 0]` all
hypotheses hold, at the points of its pointed past pair at times `-1/(n+1) → 0`.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
universe u
noncomputable section

namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence

/-- The constant sequence of one pair converges to it in the trivial correspondence on compact
time-intervals, uniformly over all of its times. -/
theorem convergesWithinOnCompacts_const {K : Set ℝ} (Q : MetricFlowPair.{u} K) :
    ConvergesWithinOnCompacts (fun _ : Option ℕ => Q)
      ((constant Q.flow Unit).reindex fun _ : Option ℕ => ()) Q.times := by
  intro a b hab
  refine ⟨measure_mono_null (sdiff_subset_sdiff_left hab) Q.null_compl,
    Eventually.of_forall fun _ => ⟨hab, fun s hs => ⟨hs.1, hs.1⟩⟩, ?_⟩
  refine tendsto_const_nhds.congr fun n => ?_
  refine ((fDistanceWithin_reindex (C := (constant Q.flow Unit).restrictTime
    (inter_subset_left : Q.times ∩ Icc a b ⊆ Q.times)) (fun _ : Option ℕ => ())
    (a := some n) (b := none)).trans ?_).symm
  exact fDistanceWithin_self_of_null_compl _ () _ (fun s hs => ⟨hs.1, hs⟩)
    (measure_mono_null (fun s hs => (hs.2 ⟨hs.1.1, hs.1⟩).elim) measure_empty)

variable {I : Set ℝ}

/-- **Journal Theorem 6.20 at the terminal time of a pointed past pair.** Let `F` be an
`H`-concentrated metric flow over an interval, `x₀` a point at a time `t₀` with an earlier time,
and `x n` points of the pointed past pair of `x₀` at times `ts n → t₀`, within primal transport
distance `D` of its conjugate heat kernel. The limit time `t₀` is not a time of the pair, and
for the constant sequence of the pair in its trivial correspondence the conclusion of journal
Theorem 6.20 holds with limit time `t₀`. -/
theorem exists_kernelFlowFrom_limit_pointedPastPair (hI : I.OrdConnected)
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I) (x₀ : F.Slice t₀)
    (hpast : ∃ s ∈ I, s < t₀) (ts : ℕ → (F.pointedPastPair t₀ x₀).times)
    (ht : Tendsto (fun n => (ts n : ℝ)) atTop (𝓝 t₀))
    (x : ∀ n, (F.pointedPastPair t₀ x₀).flow.Slice (ts n)) {D : ℝ}
    (hD : ∀ n, wassersteinOnePrimal (Measure.dirac (x n)).toProbabilityMeasure
      ((F.pointedPastPair t₀ x₀).conjugate.probability (ts n)) ≤ ENNReal.ofReal D) :
    (t₀ : ℝ) ∉ (F.pointedPastPair t₀ x₀).times ∧
    ∃ κ : ℕ → ℕ, StrictMono κ ∧
      ∃ μ : ((F.pointedPastPair t₀ x₀).flow.restrict (inter_subset_left :
        (F.pointedPastPair t₀ x₀).times ∩ Iio (t₀ : ℝ) ⊆ _)).ConjugateHeatFlow,
      (∀ s, metricVariance (μ.probability s).toMeasure (μ.probability s).toMeasure ≤
        ENNReal.ofReal (H * (t₀ - s))) ∧
      ConjugateFlowConvergesWithinOnCompacts
        (((constant (F.pointedPastPair t₀ x₀).flow Unit).reindex fun _ : Option ℕ => ()).reindex
          (Option.map κ))
        (fun o => (F.pointedPastPair t₀ x₀).times ∩ Iio ((o.map κ).elim t₀ fun n => ts n))
        (fun _ => inter_subset_left)
        (fun o => match o with
          | none => μ
          | some k => kernelFlowFrom (F.pointedPastPair t₀ x₀).flow (ts (κ k)) (x (κ k))
              inter_subset_left fun _ hs => hs.2.le)
        (F.pointedPastPair t₀ x₀).times := by
  obtain ⟨s, hs, hst⟩ := hpast
  exact ⟨fun h => lt_irrefl _ (mem_Iio.mp h.2),
    ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit
      (P := fun _ : Option ℕ => F.pointedPastPair t₀ x₀) (hI.inter ordConnected_Iic)
      (convergesWithinOnCompacts_const _)
      (fun _ => IsHConcentrated.restrict _ (IsHConcentrated.supportFlow F hF) inter_subset_left)
      ts ht ⟨t₀.2, mem_Iic.mpr le_rfl⟩ ⟨s, ⟨hs, hst.le⟩, hst⟩ x hD⟩

/-- **Journal Theorem 6.20 at the terminal time of a pointed past pair**, with (6.30) on the
compact intervals of the interval domain `I ∩ Iio t₀`. -/
theorem exists_kernelFlowFrom_limit_onCompactsIn_pointedPastPair (hI : I.OrdConnected)
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I) (x₀ : F.Slice t₀)
    (hpast : ∃ s ∈ I, s < t₀) (ts : ℕ → (F.pointedPastPair t₀ x₀).times)
    (ht : Tendsto (fun n => (ts n : ℝ)) atTop (𝓝 t₀))
    (x : ∀ n, (F.pointedPastPair t₀ x₀).flow.Slice (ts n)) {D : ℝ}
    (hD : ∀ n, wassersteinOnePrimal (Measure.dirac (x n)).toProbabilityMeasure
      ((F.pointedPastPair t₀ x₀).conjugate.probability (ts n)) ≤ ENNReal.ofReal D) :
    (t₀ : ℝ) ∉ (F.pointedPastPair t₀ x₀).times ∧
    ∃ κ : ℕ → ℕ, StrictMono κ ∧
      ∃ μ : ((F.pointedPastPair t₀ x₀).flow.restrict (inter_subset_left :
        (F.pointedPastPair t₀ x₀).times ∩ Iio (t₀ : ℝ) ⊆ _)).ConjugateHeatFlow,
      (∀ s, metricVariance (μ.probability s).toMeasure (μ.probability s).toMeasure ≤
        ENNReal.ofReal (H * (t₀ - s))) ∧
      ConjugateFlowConvergesWithinOnCompactsIn
        (((constant (F.pointedPastPair t₀ x₀).flow Unit).reindex fun _ : Option ℕ => ()).reindex
          (Option.map κ))
        (fun o => (F.pointedPastPair t₀ x₀).times ∩ Iio ((o.map κ).elim t₀ fun n => ts n))
        (fun _ => inter_subset_left)
        (fun o => match o with
          | none => μ
          | some k => kernelFlowFrom (F.pointedPastPair t₀ x₀).flow (ts (κ k)) (x (κ k))
              inter_subset_left fun _ hs => hs.2.le)
        (F.pointedPastPair t₀ x₀).times ((I ∩ Iic (t₀ : ℝ)) ∩ Iio (t₀ : ℝ)) := by
  obtain ⟨s, hs, hst⟩ := hpast
  exact ⟨fun h => lt_irrefl _ (mem_Iio.mp h.2),
    ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit_onCompactsIn
      (P := fun _ : Option ℕ => F.pointedPastPair t₀ x₀) (hI.inter ordConnected_Iic)
      (convergesWithinOnCompacts_const _)
      (fun _ => IsHConcentrated.restrict _ (IsHConcentrated.supportFlow F hF) inter_subset_left)
      ts ht ⟨t₀.2, mem_Iic.mpr le_rfl⟩ ⟨s, ⟨hs, hst.le⟩, hst⟩ x hD⟩

/-- On a type with at most one point, every probability measure is the point mass at any
point. -/
theorem toProbabilityMeasure_dirac_eq_of_forall_eq {X : Type*} [MeasurableSpace X]
    (hX : ∀ a b : X, a = b) (x : X) (μ : ProbabilityMeasure X) :
    (Measure.dirac x).toProbabilityMeasure = μ := by
  apply Subtype.ext
  ext s -
  by_cases hx : x ∈ s
  · obtain rfl : s = univ := eq_univ_of_forall fun y => hX x y ▸ hx
    simp
  · obtain rfl : s = ∅ := eq_empty_of_forall_notMem fun y hy => hx (hX y x ▸ hy)
    simp

/-- The terminal time `0` of the one-point flow over `(-∞, 0]`. -/
def onePointTerminal : Iic (0 : ℝ) := ⟨0, mem_Iic.mpr le_rfl⟩

/-- The pointed past pair of the one-point flow over `(-∞, 0]` at its point at time `0`. -/
abbrev onePointPastPair :
    MetricFlowPair.{0} (Iic (0 : ℝ) ∩ Iic (onePointTerminal : ℝ)) :=
  (onePoint (Iic (0 : ℝ))).pointedPastPair onePointTerminal PUnit.unit

/-- The times `-1/(n+1)` of the pointed past pair of the one-point flow. -/
def onePointPastTimes (n : ℕ) : onePointPastPair.times :=
  ⟨-(1 / ((n : ℝ) + 1)), mem_Iic.mpr (neg_nonpos.mpr (by positivity)),
    mem_Iio.mpr (show -(1 / ((n : ℝ) + 1)) < 0 from neg_neg_of_pos (by positivity))⟩

/-- **Non-vacuity of journal Theorem 6.20 at a limit time that is not a time of the limit
pair.** For the pointed past pair of the one-point flow over `(-∞, 0]` at time `0`, its points
at the times `-1/(n+1) → 0` satisfy every hypothesis of
`exists_kernelFlowFrom_limit_pointedPastPair` with `H = D = 0`, the limit time `0` is not a time
of the pair, and the conclusion of journal Theorem 6.20 holds. -/
theorem exists_kernelFlowFrom_limit_onePointPastPair :
    ∃ x : ∀ n, onePointPastPair.flow.Slice (onePointPastTimes n),
      Tendsto (fun n => (onePointPastTimes n : ℝ)) atTop (𝓝 0) ∧
      (∀ n, wassersteinOnePrimal (Measure.dirac (x n)).toProbabilityMeasure
        (onePointPastPair.conjugate.probability (onePointPastTimes n)) ≤ ENNReal.ofReal 0) ∧
      (0 : ℝ) ∉ onePointPastPair.times ∧
      ∃ κ : ℕ → ℕ, StrictMono κ ∧
        ∃ μ : (onePointPastPair.flow.restrict (inter_subset_left :
          onePointPastPair.times ∩ Iio (0 : ℝ) ⊆ _)).ConjugateHeatFlow,
        (∀ s, metricVariance (μ.probability s).toMeasure (μ.probability s).toMeasure ≤
          ENNReal.ofReal ((0 : ℝ≥0) * (0 - s))) ∧
        ConjugateFlowConvergesWithinOnCompacts
          (((constant onePointPastPair.flow Unit).reindex fun _ : Option ℕ => ()).reindex
            (Option.map κ))
          (fun o => onePointPastPair.times ∩
            Iio ((o.map κ).elim 0 fun n => onePointPastTimes n))
          (fun _ => inter_subset_left)
          (fun o => match o with
            | none => μ
            | some k => kernelFlowFrom onePointPastPair.flow (onePointPastTimes (κ k)) (x (κ k))
                inter_subset_left fun _ hs => hs.2.le)
          onePointPastPair.times := by
  let x : ∀ n, onePointPastPair.flow.Slice (onePointPastTimes n) := fun n =>
    Classical.choice (onePointPastPair.nonempty_slice (onePointPastTimes n))
  have ht : Tendsto (fun n => (onePointPastTimes n : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)).neg
    rw [neg_zero] at h
    exact h
  have hD (n : ℕ) : wassersteinOnePrimal (Measure.dirac (x n)).toProbabilityMeasure
      (onePointPastPair.conjugate.probability (onePointPastTimes n)) ≤ ENNReal.ofReal 0 := by
    have hX : ∀ a b : onePointPastPair.flow.Slice (onePointPastTimes n), a = b := fun a b =>
      (isometry_pointedPastPair_slice _ _ _ _).injective (Subsingleton.elim (α := PUnit.{1}) _ _)
    rw [toProbabilityMeasure_dirac_eq_of_forall_eq hX (x n), wassersteinOnePrimal_self]
    exact zero_le
  exact ⟨x, ht, hD, exists_kernelFlowFrom_limit_pointedPastPair ordConnected_Iic
    (onePoint (Iic (0 : ℝ))) (onePoint_isHConcentrated _ 0) onePointTerminal PUnit.unit
    ⟨-1, mem_Iic.mpr (by norm_num), show (-1 : ℝ) < 0 by norm_num⟩ onePointPastTimes ht x hD⟩
end Bamler.MetricFlowPair
