/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondencePast
import RicciFlow.Bamler.MetricFlow.TwoPointFlowMoments
import RicciFlow.Bamler.MetricFlow.Pair
import RicciFlow.Bamler.MetricFlow.ConjugateEvolution
import RicciFlow.Bamler.MetricFlow.CorrespondenceSliceBounds
import RicciFlow.Bamler.MetricFlow.CorrespondenceDistance
import RicciFlow.MeasureTheory.Measure.SupportOpenPositive
import RicciFlow.MeasureTheory.WassersteinOne.PrimalTopology
import RicciFlow.MeasureTheory.MetricVariance.TwoPoint
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
/-! # Terminal retention is necessary in Lemma 6.16

On the actual 100-concentrated two-point metric flow over `[-1,0]`, retain only
`-1` and swap the second ambient embedding at `0`. The distinguished uniform
probabilities have distance zero using the exceptional set `{0}` and actual
diagonal couplings. Terminal point masses have zero ambient transport cost and
satisfy domination by twice the uniform probability. Their earlier evolutions
are distinct, so their distance retaining `-1` is positive, also in the exact
past restriction appearing in journal Lemma 6.16 (pp. 1212–1213).

Thus merely embedding the terminal time is insufficient. The positive theorem
in `CorrespondenceTerminalDomination` explicitly retains that time. This module
records a counterexample to the unqualified printed bound, not a modification
of the pinned source.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace Bamler.MetricFlow.TerminalRetentionCounterexample
open Bamler Bamler.MetricFlow Bamler.TwoPointFlow
/-- The closed time interval of the counterexample. -/
abbrev I := Icc (-1 : ℝ) 0
/-- The two-point slice with distance two. -/
abbrev X := TwoPointFlow.Slice (2 : ℝ)
/-- The actual two-point metric flow with concentration constant 100. -/
abbrev F : MetricFlow I :=
  MetricFlow.twoPoint 100 2 constantCondition_hundred (by norm_num : 0 < (2 : ℝ)) I
/-- The terminal time zero. -/
def topTime : I := ⟨0, by norm_num⟩
/-- The retained past time minus one. -/
def pastTime : I := ⟨-1, by norm_num⟩
/-- Zero is the largest actual time. -/
theorem greatest (s : I) : s ≤ topTime := s.2.2
/-- The stationary uniform probability on the two-point slice. -/
def m : ProbabilityMeasure X := uniformPair (plus 2) (minus 2)

/-- Every nonnegative-time backward kernel preserves the uniform probability. -/
theorem kernel_uniform (τ : ℝ) (hτ : 0 ≤ τ) :
    TwoPointFlow.kernel 100 2 τ ∘ₘ (m : Measure X) = (m : Measure X) := by
  apply Measure.ext_of_singleton
  intro z
  have hp := (weight_pos 100 2 τ).le
  have hq : 0 ≤ 1 - weight 100 2 τ := sub_nonneg.mpr (weight_le_one (by norm_num) hτ)
  change (TwoPointFlow.kernel 100 2 τ ∘ₘ (uniformPair (plus 2) (minus 2) : Measure X)) {z} = _
  rw [Measure.bind_apply (measurableSet_singleton z) (Kernel.aemeasurable _)]
  rw [coe_uniformPair, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
  rw [kernel_apply_singleton (by norm_num : (2 : ℝ) ≠ 0),
    kernel_apply_singleton (by norm_num : (2 : ℝ) ≠ 0)]
  simp only [smul_eq_mul]
  rcases eq_or_eq_swap (plus 2) z with rfl | hz
  · simp only [plus_ne_minus (by norm_num : (2 : ℝ) ≠ 0), ↓reduceIte]
    rw [← mul_add, ← ENNReal.ofReal_add hp hq]
    norm_num [m, coe_uniformPair, plus, minus, Measure.dirac_apply, Pi.single_apply]
  · rw [swap_plus] at hz
    subst z
    simp only [(plus_ne_minus (by norm_num : (2 : ℝ) ≠ 0)).symm, ↓reduceIte]
    rw [← mul_add, ← ENNReal.ofReal_add hq hp]
    norm_num [m, coe_uniformPair, plus, minus, Measure.dirac_apply, Pi.single_apply]

/-- The actual stationary conjugate heat flow. -/
def μ : F.ConjugateHeatFlow where
  probability _ := m
  reproduction s t hst := (kernel_uniform ((t : ℝ) - s) (sub_nonneg.mpr hst)).symm

/-- The stationary probability has full support on the entire slice. -/
theorem full_support : (m : Measure X).support = univ := by
  refine eq_univ_of_forall fun x => ?_
  apply (Measure.mem_support_iff_forall x).mpr
  intro U hU
  have hx : x ∈ U := mem_of_mem_nhds hU
  rw [m, coe_uniformPair, Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
  rcases eq_or_eq_swap (plus 2) x with rfl | hx'
  · rw [Measure.dirac_apply_of_mem hx]
    simp only [smul_eq_mul, mul_one]
    exact (show (0 : ℝ≥0∞) < 1 / 2 by norm_num).trans_le (le_add_right le_rfl)
  · rw [swap_plus] at hx'
    subst x
    rw [Measure.dirac_apply_of_mem hx]
    simp only [smul_eq_mul, mul_one]
    exact (show (0 : ℝ≥0∞) < 1 / 2 by norm_num).trans_le (le_add_left le_rfl)

/-- The actual full-support metric-flow pair. -/
def P : MetricFlowPair I := MetricFlowPair.ofConjugateHeatFlow F μ (fun _ => full_support)

/-- Exchanging the two points preserves distance. -/
theorem swap_isometry : Isometry (swap : X → X) :=
  Isometry.of_dist_eq fun x y => by simp [Subtype.dist_eq, swap, Real.dist_eq]

open Classical in
/-- A correspondence that swaps only the second terminal embedding. -/
def C : Correspondence (fun _ : Bool => F) I where
  Space _ := X
  metric _ := inferInstance
  times _ := I
  subset_domain _ := subset_rfl
  subset_ambient _ := subset_rfl
  embedding b t x := if b = true ∧ (t : ℝ) = 0 then swap x else x
  isometry_embedding b t := by
    by_cases h : b = true ∧ (t : ℝ) = 0
    · simpa [h] using swap_isometry
    · apply Isometry.of_dist_eq
      intro x y
      simp only [h, ite_false]

/-- At earlier nonzero times, actual diagonal kernel transport has zero cost. -/
theorem diagonal_cost (s t : C.commonTimes false true) (hst : s ≤ t)
    (hs : (s : ℝ) ≠ 0) (x : X) : C.kernelTransportCost false true s t hst (x, x) = 0 := by
  have he : C.embedding true ⟨s, s.2.2⟩ = C.embedding false ⟨s, s.2.1⟩ := by
    funext y
    simp [C, hs]
  unfold Correspondence.kernelTransportCost
  rw [he]
  exact (wassersteinOnePrimal_map_eq_of_complete_source
    (F.kernelProbability ⟨s, s.2.1⟩ ⟨t, t.2.1⟩ hst x)
    (F.kernelProbability ⟨s, s.2.1⟩ ⟨t, t.2.1⟩ hst x)
    (C.isometry_embedding false ⟨s, s.2.1⟩)).trans (wassersteinOnePrimal_self _)

/-- Actual admissible diagonal couplings at every positive radius, retaining minus one. -/
def comparison {r : ℝ} (hr : 0 < r) : C.AdmissibleComparison false true μ μ {-1} r where
  positive := hr
  exceptional := {0}
  measurable_exceptional := (measurableSet_singleton 0).nullMeasurableSet
  exceptional_subset := by rintro t rfl; norm_num [I]
  retained := by intro t ht; subst t; norm_num
  defined := fun _ ht => ⟨ht.1, ht.1⟩
  coupling _ := (m : Measure X).map (fun x => (x,x))
  isCoupling _ := Measure.isCoupling_diagonal _
  volume_le := by simp
  kernel_cost_le s t hst := by
    let s' : C.commonTimes false true := ⟨s, s.2.1, s.2.1⟩
    let t' : C.commonTimes false true := ⟨t, t.2.1, t.2.1⟩
    have hs : (s' : ℝ) ≠ 0 := s.2.2
    calc
      _ = ∫⁻ x, C.kernelTransportCost false true s' t' hst (x,x) ∂(m : Measure X) :=
        lintegral_map (C.measurable_kernelTransportCost false true s' t' hst)
          (measurable_id.prodMk measurable_id)
      _ = ∫⁻ _ : X, (0 : ℝ≥0∞) ∂(m : Measure X) :=
        lintegral_congr (fun x => diagonal_cost s' t' hst hs x)
      _ = 0 := lintegral_zero
      _ ≤ _ := zero_le

/-- The original distinguished flows have zero distance in this correspondence. -/
theorem old_distance_zero : C.fDistanceWithin false true μ μ {-1} = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  rw [zero_add]
  exact (Correspondence.fDistanceWithin_le_of_comparison
    (comparison (r := ε) (by exact_mod_cast hε))).trans_eq (by simp)

/-- The conjugate heat flow from the positive terminal point mass. -/
def νplus := F.conjugateHeatFlowOfTerminal topTime greatest
  (Measure.dirac (plus 2)).toProbabilityMeasure

/-- The conjugate heat flow from the negative terminal point mass. -/
def νminus := F.conjugateHeatFlowOfTerminal topTime greatest
  (Measure.dirac (minus 2)).toProbabilityMeasure

/-- The positive terminal evolution realizes its prescribed point mass. -/
theorem plus_terminal :
    νplus.probability topTime = (Measure.dirac (plus 2)).toProbabilityMeasure :=
  F.conjugateHeatFlowOfTerminal_terminal _ _ _

/-- The negative terminal evolution realizes its prescribed point mass. -/
theorem minus_terminal :
    νminus.probability topTime = (Measure.dirac (minus 2)).toProbabilityMeasure :=
  F.conjugateHeatFlowOfTerminal_terminal _ _ _

/-- The new left terminal probability is dominated by twice the original one. -/
theorem terminal_domination : (νplus.probability topTime).toMeasure ≤
    (2 : ℝ≥0∞) • (μ.probability topTime).toMeasure := by
  rw [plus_terminal]
  change Measure.dirac (plus 2) ≤ (2 : ℝ≥0∞) • (m : Measure X)
  rw [m, coe_uniformPair, smul_add, smul_smul, smul_smul]
  simp only [one_div, ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞), one_smul]
  exact Measure.le_iff.mpr fun _ _ => le_add_right le_rfl

/-- The actual ambient transport cost between the new terminal probabilities. -/
def terminalCost : ℝ≥0∞ := wassersteinOnePrimal
  ((νplus.probability topTime).map (C.embedding false topTime))
  ((νminus.probability topTime).map (C.embedding true topTime))

/-- The swapped terminal embedding makes the new terminal transport cost zero. -/
theorem terminal_cost_zero : terminalCost = 0 := by
  have hmap (b : Bool) (x : X) :
      (Measure.dirac x).toProbabilityMeasure.map (C.embedding b topTime) =
        (Measure.dirac (C.embedding b topTime x)).toProbabilityMeasure :=
    Subtype.ext (Measure.map_dirac' (C.measurable_embedding b topTime) x)
  unfold terminalCost
  rw [plus_terminal, minus_terminal, hmap, hmap, wassersteinOnePrimal_dirac_dirac_of_borel]
  have he : C.embedding false topTime (plus 2) = C.embedding true topTime (minus 2) := by
    simp [C, topTime, swap_minus]
  rw [he, edist_self]

/-- The positive evolution at minus one is its actual backward kernel row. -/
theorem plus_past :
    (νplus.probability pastTime).toMeasure = TwoPointFlow.kernel 100 2 1 (plus 2) := by
  change (Measure.dirac (plus 2)).bind (F.kernel pastTime topTime (greatest pastTime)) = _
  rw [Measure.dirac_bind (Kernel.measurable _) (plus 2)]
  norm_num [F, pastTime, topTime]

/-- The negative evolution at minus one is its actual backward kernel row. -/
theorem minus_past :
    (νminus.probability pastTime).toMeasure = TwoPointFlow.kernel 100 2 1 (minus 2) := by
  change (Measure.dirac (minus 2)).bind (F.kernel pastTime topTime (greatest pastTime)) = _
  rw [Measure.dirac_bind (Kernel.measurable _) (minus 2)]
  norm_num [F, pastTime, topTime]

/-- The two backward evolutions at minus one are distinct probabilities. -/
theorem distinct_past_probabilities : νplus.probability pastTime ≠ νminus.probability pastTime := by
  intro h
  have he := congrArg (fun ρ : ProbabilityMeasure X => (ρ : Measure X) {plus 2}) h
  rw [plus_past, minus_past, kernel_apply_singleton (by norm_num : (2 : ℝ) ≠ 0),
    kernel_apply_singleton (by norm_num : (2 : ℝ) ≠ 0)] at he
  simp only [plus_ne_minus (by norm_num : (2 : ℝ) ≠ 0), ↓reduceIte] at he
  have hp := (weight_pos 100 2 1).le
  have hq : 0 ≤ 1 - weight 100 2 1 := sub_nonneg.mpr (weight_le_one (by norm_num) (by norm_num))
  have he' := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq] at he'
  linarith [half_lt_weight 100 2 1]

/-- The ambient transport cost at minus one equals its actual source cost. -/
theorem past_cost_eq : wassersteinOnePrimal
    ((νplus.probability pastTime).map (C.embedding false pastTime))
    ((νminus.probability pastTime).map (C.embedding true pastTime)) =
      wassersteinOnePrimal (νplus.probability pastTime) (νminus.probability pastTime) := by
  have he : C.embedding true pastTime = C.embedding false pastTime := by
    funext x
    change (if true = true ∧ (-1 : ℝ) = 0 then swap x else x) =
      (if false = true ∧ (-1 : ℝ) = 0 then swap x else x)
    norm_num
  rw [he]
  exact wassersteinOnePrimal_map_eq_of_complete_source _ _
    (C.isometry_embedding false pastTime)

/-- The backward probabilities have strictly positive transport distance. -/
theorem past_cost_positive : 0 < wassersteinOnePrimal
    (νplus.probability pastTime) (νminus.probability pastTime) :=
  pos_iff_ne_zero.mpr fun h => distinct_past_probabilities
    ((wassersteinOnePrimal_eq_zero_iff _ _).mp h)

/-- The retained past slice supplies a lower bound on flow distance. -/
theorem past_cost_lower : wassersteinOnePrimal
    (νplus.probability pastTime) (νminus.probability pastTime) ≤
      C.fDistanceWithin false true νplus νminus {-1} := by
  apply Correspondence.le_fDistanceWithin
  intro r D
  let t : (I \ D.exceptional : Set ℝ) := ⟨-1, D.retained (mem_singleton _)⟩
  have h := D.wassersteinOnePrimal_le t
  have he : wassersteinOnePrimal
      ((νplus.probability (C.leftTime false true (D.commonTime t))).map
        (C.embedding false ⟨t, (D.defined t.2).1⟩))
      ((νminus.probability (C.rightTime false true (D.commonTime t))).map
        (C.embedding true ⟨t, (D.defined t.2).2⟩)) =
        wassersteinOnePrimal (νplus.probability pastTime) (νminus.probability pastTime) :=
    past_cost_eq
  exact he.symm.trans_le h

/-- The new conjugate heat flows have strictly positive distance. -/
theorem new_distance_positive : 0 < C.fDistanceWithin false true νplus νminus {-1} :=
  past_cost_positive.trans_le past_cost_lower

/-- The whole-past terminal-domination bound fails when the terminal time is only embedded. -/
theorem bound_fails_without_retaining_terminal :
    ¬ C.fDistanceWithin false true νplus νminus {-1} ≤
      4 * 2 * C.fDistanceWithin false true μ μ {-1} + terminalCost := by
  rw [old_distance_zero, terminal_cost_zero, mul_zero, add_zero]
  exact not_le_of_gt new_distance_positive

/-- Both source slices are fully embedded at the terminal time. -/
theorem fully_defined_at_terminal : C.IsFullyDefinedOn {0} := by
  intro b t ht
  subst t
  norm_num [C, I]

/-- The embedded terminal time is not retained. -/
theorem terminal_not_retained : (0 : ℝ) ∉ ({-1} : Set ℝ) := by norm_num

/-- Strict positivity persists in the exact past restriction of the printed lemma. -/
theorem past_restriction_distance_positive :
    0 < (C.past 0).fDistanceWithin false true
      (νplus.restrict F (inter_subset_left : I ∩ Iic 0 ⊆ I))
      (νminus.restrict F inter_subset_left) (({-1} : Set ℝ) ∩ Iic 0) := by
  apply past_cost_positive.trans_le
  apply Correspondence.le_fDistanceWithin
  intro r D
  let t : ((I ∩ Iic 0) \ D.exceptional : Set ℝ) :=
    ⟨-1, D.retained (by norm_num)⟩
  have h := D.wassersteinOnePrimal_le t
  change wassersteinOnePrimal
    ((νplus.probability pastTime).map (C.embedding false pastTime))
    ((νminus.probability pastTime).map (C.embedding true pastTime)) ≤ ENNReal.ofReal r at h
  exact past_cost_eq.symm.trans_le h

/-- Exact past-restriction form of the printed Lemma 6.16 fails without terminal retention. -/
theorem printed_past_bound_fails :
    ¬ (C.past 0).fDistanceWithin false true
      (νplus.restrict F (inter_subset_left : I ∩ Iic 0 ⊆ I))
      (νminus.restrict F inter_subset_left) (({-1} : Set ℝ) ∩ Iic 0) ≤
        4 * 2 * C.fDistanceWithin false true μ μ {-1} + terminalCost := by
  rw [old_distance_zero, terminal_cost_zero, mul_zero, add_zero]
  exact not_le_of_gt past_restriction_distance_positive

/-- The actual full-support metric-flow pair is 100-concentrated. -/
theorem actual_pair_concentrated : P.flow.IsHConcentrated 100 := by
  change F.IsHConcentrated 100
  exact MetricFlow.twoPoint_isHConcentrated_of_le (by norm_num)

end Bamler.MetricFlow.TerminalRetentionCounterexample
