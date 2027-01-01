/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Intrinsic
import RicciFlow.Bamler.MetricFlow.EuclideanFlowTangent
import RicciFlow.Bamler.MetricFlow.TwoPointFlowMoments

/-!
# Examples of intrinsic and non-intrinsic metric flows

Consumers of journal Definition 8.1 and Theorem 8.2 (Bamler, Invent. Math. 233 (2023), Section 8)
on the two explicit metric flows of the repository.

* The Euclidean flow of journal Example 3.48 is intrinsic at every time
  (`euclideanFlow_isIntrinsic`), and it satisfies every hypothesis of journal Theorem 8.2 with
  `H = 4n` (`euclideanFlow_isAlmostAlwaysIntrinsic_of_dense`).
* The two-point flow `X_{C,D}` of journal Example 3.50 is intrinsic at no time: a two-point
  space of positive diameter has no approximate midpoints (`TwoPointFlow.not_isLengthSpace`).
  Over `ℝ` it is `C`-concentrated and of full support, yet not almost always intrinsic
  (`twoPoint_univ_not_isAlmostAlwaysIntrinsic`), so the hypothesis of Theorem 8.2 that the flow
  is intrinsic on a dense set of times cannot be dropped.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Bamler.MetricFlow

/-! ### The Euclidean flow -/

/-- **The Euclidean flow is intrinsic** (journal Definition 8.1 on journal Example 3.48): each
slice `ℝⁿ` is a length space. -/
theorem euclideanFlow_isIntrinsic (n : ℕ) (I : Set ℝ) : (euclideanFlow n I).IsIntrinsic :=
  fun _ => NormedSpace.isLengthSpace (EuclideanSpace ℝ (Fin n))

/-- **Journal Theorem 8.2 on the Euclidean flow.** Over an interval, the Euclidean flow satisfies
every hypothesis of Theorem 8.2 with `H = 4n` and the dense set of all times, and the theorem
gives that it is almost always intrinsic. -/
theorem euclideanFlow_isAlmostAlwaysIntrinsic_of_dense (n : ℕ) {I : Set ℝ}
    (hI : I.OrdConnected) : (euclideanFlow n I).IsAlmostAlwaysIntrinsic :=
  (euclideanFlow n I).isAlmostAlwaysIntrinsic_of_dense hI
    (euclideanFlow_isHConcentrated n I (H := 4 * n) (by push_cast; rfl))
    (sliceSupport_euclideanFlow n I) dense_univ
    (fun s _ => euclideanFlow_isIntrinsic n I s)

/-! ### The two-point flow -/

/-- A two-point space of positive diameter is not a length space: neither point is an
approximate midpoint of the two points. -/
theorem TwoPointFlow.not_isLengthSpace {D : ℝ} (hD : 0 < D) :
    ¬ IsLengthSpace (TwoPointFlow.Slice D) := by
  intro h
  obtain ⟨z, hz⟩ := h.exists_max_dist_le (TwoPointFlow.plus D) (TwoPointFlow.minus D)
    (show (0 : ℝ) < D / 4 by positivity)
  rw [TwoPointFlow.dist_plus_minus hD] at hz
  rcases TwoPointFlow.eq_or_eq_swap (TwoPointFlow.plus D) z with rfl | rfl
  · have h1 := (le_max_right _ _).trans hz
    rw [TwoPointFlow.dist_plus_minus hD] at h1
    linarith
  · have h1 := (le_max_left _ _).trans hz
    rw [TwoPointFlow.dist_swap hD] at h1
    linarith

variable {C D : ℝ} {hC : TwoPointFlow.ConstantCondition C} {hD : 0 < D}

/-- **The two-point flow is intrinsic at no time.** -/
theorem twoPoint_not_isIntrinsicAt {I : Set ℝ} (t : I) :
    ¬ (twoPoint C D hC hD I).IsIntrinsicAt t :=
  TwoPointFlow.not_isLengthSpace hD

/-- The two-point flow has full support at every time: every strictly backward row charges both
points. -/
theorem twoPoint_sliceSupport_eq_univ {I : Set ℝ} (s : I) :
    (twoPoint C D hC hD I).sliceSupport s = univ := by
  refine eq_univ_of_forall fun y => ?_
  simp only [sliceSupport, mem_iInter]
  intro t hst x
  rw [Measure.mem_support_iff_forall]
  intro U hU
  exact (twoPoint_kernel_apply_pos hst x y).trans_le
    (measure_mono (singleton_subset_iff.2 (mem_of_mem_nhds hU)))

/-- Over a time set of positive measure, the two-point flow is not almost always intrinsic. -/
theorem twoPoint_not_isAlmostAlwaysIntrinsic {I : Set ℝ} (hI : volume I ≠ 0) :
    ¬ (twoPoint C D hC hD I).IsAlmostAlwaysIntrinsic := by
  intro h
  apply hI
  have hset : Subtype.val '' {t : I | ¬ (twoPoint C D hC hD I).IsIntrinsicAt t} = I := by
    ext s
    exact ⟨fun ⟨t, _, hts⟩ => hts ▸ t.2, fun hs => ⟨⟨s, hs⟩, twoPoint_not_isIntrinsicAt _, rfl⟩⟩
  rw [IsAlmostAlwaysIntrinsic, hset] at h
  exact h

/-- **The dense-intrinsic hypothesis of journal Theorem 8.2 has teeth.** Over `ℝ`, the two-point
flow `X_{C,D}` is `C`-concentrated and of full support at every time, but it is not almost always
intrinsic; it is intrinsic at no time. -/
theorem twoPoint_univ_not_isAlmostAlwaysIntrinsic :
    (twoPoint C D hC hD univ).IsHConcentrated (Real.toNNReal C) ∧
      (∀ s, (twoPoint C D hC hD univ).sliceSupport s = univ) ∧
      ¬ (twoPoint C D hC hD univ).IsAlmostAlwaysIntrinsic :=
  ⟨twoPoint_isHConcentrated_of_le (Real.le_coe_toNNReal C), twoPoint_sliceSupport_eq_univ,
    twoPoint_not_isAlmostAlwaysIntrinsic (by simp)⟩

end Bamler.MetricFlow
