/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityTimeGapInterpolationCanonicalDerivative
import Mathlib.Topology.Order.LeftRightNhds

/-! # The negligible retained endpoints of complementary intervals -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- Retained times that are isolated on the right form a countable set. -/
theorem timeGap_retained_not_accumulation_countable (S : Set ℝ) :
    {t ∈ S | t ∉ closure (S ∩ Ioi t)}.Countable := by
  apply (countable_setOfPred_isolated_right_within (s := S)).mono
  intro t ht
  exact ⟨ht.1, by simpa only [mem_closure_iff_nhdsWithin_neBot, not_neBot] using ht.2⟩

/-- Almost every retained time is a right accumulation time. Consequently the
canonical derivative agrees with the supplied retained derivative there. -/
theorem timeGapInterpolateDerivative_ae_eq_on_retained
    (S : Set ℝ) (F d : ℝ → ℝ) :
    ∀ᵐ t, t ∈ S → timeGapInterpolateDerivative S F d t = d t := by
  filter_upwards [(timeGap_retained_not_accumulation_countable S).ae_notMem volume]
    with t ht htS
  by_cases htacc : t ∈ closure (S ∩ Ioi t)
  · exact timeGapInterpolateDerivative_of_accumulation htacc
  · exact (ht ⟨htS, htacc⟩).elim

/-- The secant slope between the canonical endpoints of a missing time. -/
def timeGapInteriorSlope (S : Set ℝ) (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  (F (timeGapRight S t) - F (timeGapLeft S t)) / (timeGapRight S t - timeGapLeft S t)

/-- Away from the retained set, the canonical derivative is the actual secant
between nearest retained times. -/
theorem timeGapInterpolateDerivative_of_not_mem {S : Set ℝ} (hS : IsCompact S)
    {F d : ℝ → ℝ} {t : ℝ} (ht : t ∉ S) :
    timeGapInterpolateDerivative S F d t = timeGapInteriorSlope S F t := by
  have htacc : t ∉ closure (S ∩ Ioi t) :=
    fun h => ht (closure_minimal inter_subset_left hS.isClosed h)
  have heq : S ∩ Ioi t = S ∩ Ici t := by
    ext u
    constructor
    · intro hu
      exact ⟨hu.1, show t ≤ u from hu.2.le⟩
    · intro hu
      refine ⟨hu.1, show t < u from lt_of_le_of_ne hu.2 ?_⟩
      intro htu
      exact ht (htu.symm ▸ hu.1)
  simp only [timeGapInterpolateDerivative, ite_eq_right htacc, heq, timeGapInteriorSlope,
    timeGapRight]

/-- The retained derivative on the compact set, and the actual secant slope
on each complementary gap. -/
def timeGapPiecewiseDerivative (S : Set ℝ) (F d : ℝ → ℝ) : ℝ → ℝ := by
  classical
  exact S.piecewise d (timeGapInteriorSlope S F)

/-- The exceptional retained left endpoints may be discarded for integration.
Thus the derivative is the prescribed retained derivative on `S` and the actual
affine slope on its complement, almost everywhere. -/
theorem timeGapInterpolateDerivative_ae_eq_piecewise {S : Set ℝ} (hS : IsCompact S)
    (F d : ℝ → ℝ) :
    timeGapInterpolateDerivative S F d =ᵐ[volume] timeGapPiecewiseDerivative S F d := by
  classical
  unfold timeGapPiecewiseDerivative
  filter_upwards [timeGapInterpolateDerivative_ae_eq_on_retained S F d] with t ht
  by_cases htS : t ∈ S
  · simpa only [piecewise_eq_of_mem S d (timeGapInteriorSlope S F) htS] using ht htS
  · simpa only [piecewise_eq_of_notMem S d (timeGapInteriorSlope S F) htS] using
      timeGapInterpolateDerivative_of_not_mem hS htS

end RicciFlow.VolumeDichotomy
