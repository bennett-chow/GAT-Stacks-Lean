/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

/-!
# The bounded-test Wasserstein distance

The extended nonnegative supremum of integral differences over bounded
1-Lipschitz functions defines the dual Wasserstein distance. This file proves
its elementary algebra, exact Dirac first moments, and finiteness on bounded
spaces. The construction uses the canonical `ProbabilityMeasure` type and
`Measure.toProbabilityMeasure`; it installs no new metric or topology instance.

Dirac identities allow an infinite first moment. Separation of measures,
comparison with coupling costs, and compatibility with weak convergence are
not asserted here. These are distinct contracts in the Bamler blueprint.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open MeasureTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace MeasureTheory.ProbabilityMeasure

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The dual 1-Wasserstein distance, allowing infinite first moments. -/
noncomputable def wassersteinOne (μ ν : ProbabilityMeasure X) : ℝ≥0∞ :=
  ⨆ (f : X →ᵇ ℝ) (_ : LipschitzWith 1 f),
    ENNReal.ofReal ((∫ x, f x ∂(μ : Measure X)) - ∫ x, f x ∂(ν : Measure X))

/-- An upper bound for the dual distance is equivalent to an upper bound for every test. -/
theorem wassersteinOne_le_iff (μ ν : ProbabilityMeasure X) (r : ℝ≥0∞) :
    wassersteinOne μ ν ≤ r ↔ ∀ (f : X →ᵇ ℝ), LipschitzWith 1 f →
      ENNReal.ofReal ((∫ x, f x ∂(μ : Measure X)) - ∫ x, f x ∂(ν : Measure X)) ≤ r := by
  simp only [wassersteinOne, iSup_le_iff]

/-- Every bounded 1-Lipschitz test bounds its integral difference by the dual distance. -/
theorem ofReal_integral_sub_le_wassersteinOne (μ ν : ProbabilityMeasure X)
    (f : X →ᵇ ℝ) (hf : LipschitzWith 1 f) :
    ENNReal.ofReal ((∫ x, f x ∂(μ : Measure X)) - ∫ x, f x ∂(ν : Measure X)) ≤
      wassersteinOne μ ν :=
  le_iSup_of_le f (le_iSup_of_le hf le_rfl)

/-- The dual distance from a probability measure to itself vanishes. -/
@[simp] theorem wassersteinOne_self (μ : ProbabilityMeasure X) : wassersteinOne μ μ = 0 := by
  simp [wassersteinOne]

private theorem wassersteinOne_le_swap (μ ν : ProbabilityMeasure X) :
    wassersteinOne μ ν ≤ wassersteinOne ν μ := by
  refine (wassersteinOne_le_iff μ ν _).2 ?_
  intro f hf
  simpa only [BoundedContinuousFunction.neg_apply, integral_neg, neg_sub_neg] using
    ofReal_integral_sub_le_wassersteinOne ν μ (-f) hf.neg

/-- Negation of a test proves symmetry. -/
theorem wassersteinOne_comm (μ ν : ProbabilityMeasure X) :
    wassersteinOne μ ν = wassersteinOne ν μ :=
  le_antisymm (wassersteinOne_le_swap μ ν) (wassersteinOne_le_swap ν μ)

/-- The dual distance satisfies the extended triangle inequality. -/
theorem wassersteinOne_triangle (μ ν ξ : ProbabilityMeasure X) :
    wassersteinOne μ ξ ≤ wassersteinOne μ ν + wassersteinOne ν ξ := by
  refine (wassersteinOne_le_iff μ ξ _).2 ?_
  intro f hf
  calc
    ENNReal.ofReal ((∫ x, f x ∂(μ : Measure X)) - ∫ x, f x ∂(ξ : Measure X)) =
        ENNReal.ofReal (((∫ x, f x ∂(μ : Measure X)) - ∫ x, f x ∂(ν : Measure X)) +
          ((∫ x, f x ∂(ν : Measure X)) - ∫ x, f x ∂(ξ : Measure X))) := by
      rw [sub_add_sub_cancel]
    _ ≤ ENNReal.ofReal ((∫ x, f x ∂(μ : Measure X)) - ∫ x, f x ∂(ν : Measure X)) +
        ENNReal.ofReal ((∫ x, f x ∂(ν : Measure X)) - ∫ x, f x ∂(ξ : Measure X)) :=
      ENNReal.ofReal_add_le
    _ ≤ wassersteinOne μ ν + wassersteinOne ν ξ :=
      add_le_add (ofReal_integral_sub_le_wassersteinOne μ ν f hf)
        (ofReal_integral_sub_le_wassersteinOne ν ξ f hf)

variable [OpensMeasurableSpace X]

private theorem wassersteinOne_dirac_le (x : X) (μ : ProbabilityMeasure X) :
    wassersteinOne (Measure.dirac x).toProbabilityMeasure μ ≤ ∫⁻ y, edist x y ∂(μ : Measure X) := by
  refine (wassersteinOne_le_iff _ _ _).2 ?_
  intro f hf
  change ENNReal.ofReal ((∫ y, f y ∂Measure.dirac x) - ∫ y, f y ∂(μ : Measure X)) ≤ _
  rw [integral_dirac' _ _ f.continuous.stronglyMeasurable]
  calc
    ENNReal.ofReal (f x - ∫ y, f y ∂(μ : Measure X)) ≤
        edist (f x) (∫ y, f y ∂(μ : Measure X)) := by
      rw [edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ = edist (∫ _, f x ∂(μ : Measure X)) (∫ y, f y ∂(μ : Measure X)) := by simp
    _ ≤ ∫⁻ y, edist (f x) (f y) ∂(μ : Measure X) :=
      edist_integral_le_lintegral_edist (integrable_const _) (f.integrable _)
    _ ≤ ∫⁻ y, edist x y ∂(μ : Measure X) :=
      lintegral_mono fun y => by simpa using hf x y

private noncomputable def truncatedDist (x : X) (k : ℝ≥0) : X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun y => min (dist x y) (k : ℝ),
      (continuous_const.dist continuous_id).min continuous_const⟩ k (by
        intro y z
        change dist (min (dist x y) (k : ℝ)) (min (dist x z) (k : ℝ)) ≤ k
        rw [Real.dist_eq, abs_sub_le_iff]
        have hy : 0 ≤ min (dist x y) (k : ℝ) := le_min dist_nonneg k.coe_nonneg
        have hz : 0 ≤ min (dist x z) (k : ℝ) := le_min dist_nonneg k.coe_nonneg
        have hyk : min (dist x y) (k : ℝ) ≤ k := min_le_right _ _
        have hzk : min (dist x z) (k : ℝ) ≤ k := min_le_right _ _
        constructor <;> linarith)

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
private theorem truncatedDist_lipschitz (x : X) (k : ℝ≥0) :
    LipschitzWith 1 (truncatedDist x k) :=
  (LipschitzWith.dist_right x).min_const k

private theorem lintegral_truncatedDist_le (x : X) (μ : ProbabilityMeasure X) (k : ℝ≥0) :
    (∫⁻ y, min (edist x y) (k : ℝ≥0∞) ∂(μ : Measure X)) ≤
      wassersteinOne (Measure.dirac x).toProbabilityMeasure μ := by
  have h := ofReal_integral_sub_le_wassersteinOne
    ((Measure.dirac x).toProbabilityMeasure : ProbabilityMeasure X) μ
    (-truncatedDist x k) (truncatedDist_lipschitz x k).neg
  change ENNReal.ofReal ((∫ y, -truncatedDist x k y ∂Measure.dirac x) -
    ∫ y, -truncatedDist x k y ∂(μ : Measure X)) ≤ _ at h
  rw [integral_dirac' (fun y => -truncatedDist x k y) x
    (truncatedDist x k).continuous.neg.stronglyMeasurable,
    integral_neg] at h
  have hxx : truncatedDist x k x = 0 := by simp [truncatedDist]
  rw [hxx, neg_zero, zero_sub, neg_neg,
    ofReal_integral_eq_lintegral_ofReal ((truncatedDist x k).integrable _)] at h
  · simpa only [truncatedDist, BoundedContinuousFunction.mkOfBound_coe,
      ContinuousMap.coe_mk, ENNReal.ofReal_min, ← edist_dist, ENNReal.ofReal_coe_nnreal] using h
  · exact Filter.Eventually.of_forall fun y => le_min dist_nonneg k.coe_nonneg

/-- Distance from a Dirac probability is exactly the extended first moment. -/
theorem wassersteinOne_dirac (x : X) (μ : ProbabilityMeasure X) :
    wassersteinOne (Measure.dirac x).toProbabilityMeasure μ = ∫⁻ y, edist x y ∂(μ : Measure X) := by
  refine le_antisymm (wassersteinOne_dirac_le x μ) ?_
  have hsup (y : X) : (⨆ k : ℕ, min (edist x y) (k : ℝ≥0∞)) = edist x y := by
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  calc
    (∫⁻ y, edist x y ∂(μ : Measure X)) =
        ∫⁻ y, ⨆ k : ℕ, min (edist x y) (k : ℝ≥0∞) ∂(μ : Measure X) := by
      apply lintegral_congr
      intro y
      exact (hsup y).symm
    _ = ⨆ k : ℕ, ∫⁻ y, min (edist x y) (k : ℝ≥0∞) ∂(μ : Measure X) := by
      apply lintegral_iSup
      · exact fun k => measurable_edist_right.min measurable_const
      · exact fun k l h y => min_le_min_left _ (by exact_mod_cast h)
    _ ≤ wassersteinOne (Measure.dirac x).toProbabilityMeasure μ :=
      iSup_le fun k => by simpa using lintegral_truncatedDist_le x μ (k : ℝ≥0)

/-- The Dirac embedding preserves the extended distance. -/
@[simp] theorem wassersteinOne_dirac_dirac (x y : X) :
    wassersteinOne (Measure.dirac x).toProbabilityMeasure (Measure.dirac y).toProbabilityMeasure =
      edist x y := by
  exact (wassersteinOne_dirac x (Measure.dirac y).toProbabilityMeasure).trans
    (lintegral_dirac' _ measurable_edist_right)

omit [OpensMeasurableSpace X] in
/-- The absolute difference of test integrals is controlled by the dual distance. -/
theorem edist_integral_le_wassersteinOne (μ ν : ProbabilityMeasure X)
    (f : X →ᵇ ℝ) (hf : LipschitzWith 1 f) :
    edist (∫ x, f x ∂(μ : Measure X)) (∫ x, f x ∂(ν : Measure X)) ≤
      wassersteinOne μ ν := by
  rw [edist_dist, Real.dist_eq, abs_eq_max_neg, ENNReal.ofReal_max, max_le_iff]
  constructor
  · exact ofReal_integral_sub_le_wassersteinOne μ ν f hf
  · rw [neg_sub, wassersteinOne_comm]
    exact ofReal_integral_sub_le_wassersteinOne ν μ f hf

/-- On a bounded space the dual distance is at most the diameter. -/
theorem wassersteinOne_le_diam [BoundedSpace X] (μ ν : ProbabilityMeasure X) :
    wassersteinOne μ ν ≤ ENNReal.ofReal (Metric.diam (Set.univ : Set X)) := by
  refine (wassersteinOne_le_iff _ _ _).2 ?_
  intro f hf
  apply ENNReal.ofReal_le_ofReal
  rw [sub_le_iff_le_add]
  have h (y : X) : (∫ x, f x ∂(μ : Measure X)) ≤
      f y + Metric.diam (Set.univ : Set X) := by
    calc
      _ ≤ ∫ _, f y + Metric.diam (Set.univ : Set X) ∂(μ : Measure X) := by
        apply integral_mono (f.integrable _) (integrable_const _)
        intro x
        have := hf.le_add_mul x y
        simp only [NNReal.coe_one, one_mul] at this
        exact this.trans (add_le_add le_rfl
          (Metric.dist_le_diam_of_mem (Bornology.isBounded_univ.mpr inferInstance)
            (Set.mem_univ x) (Set.mem_univ y)))
      _ = _ := by simp
  calc
    _ = ∫ _, (∫ x, f x ∂(μ : Measure X)) ∂(ν : Measure X) := by simp
    _ ≤ ∫ y, f y + Metric.diam (Set.univ : Set X) ∂(ν : Measure X) :=
      integral_mono (integrable_const _) ((f.integrable _).add (integrable_const _)) h
    _ = _ := by rw [integral_add (f.integrable _) (integrable_const _)]; simp [add_comm]

/-- The dual distance is finite on every bounded space. -/
theorem wassersteinOne_ne_top [BoundedSpace X] (μ ν : ProbabilityMeasure X) :
    wassersteinOne μ ν ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (wassersteinOne_le_diam μ ν)

end MeasureTheory.ProbabilityMeasure
