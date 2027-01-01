/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatTimeContinuation
import Mathlib.Analysis.Distribution.Support

/-! # Vanishing of the literal time-test defect and its distributional support -/
noncomputable section
open Set MeasureTheory TopologicalSpace
open scoped Distributions
namespace RicciFlow.VolumeDichotomy

/-- The canonical distributional support of the actual scalar time-test
pairing. It is distinguished from the primitive support used in continuation. -/
def weakHeatTimeDistributionSupport (U q : ℝ → ℝ) (Ω : Opens ℝ) : Set ℝ :=
  Distribution.dsupport (weakHeatTimeDefect U q : 𝓓(Ω, ℝ) → ℝ)

theorem weakHeatTimeDistributionSupport_isClosed (U q : ℝ → ℝ) (Ω : Opens ℝ) :
    IsClosed (weakHeatTimeDistributionSupport U q Ω) := Distribution.isClosed_dsupport

/-- Vanishing on actual tests says that the entire defect functional is zero. -/
theorem WeakHeatTimeEquationOn.defect_eq_zero {U q : ℝ → ℝ} {Ω : Opens ℝ}
    (h : WeakHeatTimeEquationOn U q Ω) :
    (weakHeatTimeDefect U q : 𝓓(Ω, ℝ) → ℝ) = 0 := by
  funext φ
  exact h φ

/-- The actual defect's distributional support is empty after the weak
equation has been proved. No empty-support-to-zero converse is assumed. -/
theorem WeakHeatTimeEquationOn.distributionSupport_eq_empty {U q : ℝ → ℝ} {Ω : Opens ℝ}
    (h : WeakHeatTimeEquationOn U q Ω) : weakHeatTimeDistributionSupport U q Ω = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro t ht
  exact (Distribution.mem_dsupport_iff t).mp ht ∅ (fun φ _ => h φ) isClosed_empty

/-- The retained-identity Baire continuation annihilates the actual defect
functional and its canonical distributional support on the local time domain. -/
theorem weakHeatTime_distribution_defect_vanishes_of_retained_patches
    {U q : ℝ → ℝ} {A B : ℝ} (hAB : A < B)
    (hU : ContinuousOn U (Ioo A B)) (hq : IntervalIntegrable q volume A B)
    (hpatch : ∀ S : Set (Ioo A B), IsClosed S → S.Nonempty →
      WeakHeatTimeGapFTCOff U q S →
      ∃ V : Set (Ioo A B), IsOpen V ∧ (S ∩ V).Nonempty ∧
        WeakHeatTimeRetainedIdentityPatch U q S V) :
    (weakHeatTimeDefect U q : 𝓓(⟨Ioo A B, isOpen_Ioo⟩, ℝ) → ℝ) = 0 ∧
      weakHeatTimeDistributionSupport U q ⟨Ioo A B, isOpen_Ioo⟩ = ∅ := by
  have h := weakHeatTime_equationOn_of_retained_identity_patches hAB hU hq hpatch
  exact ⟨h.defect_eq_zero, h.distributionSupport_eq_empty⟩

end RicciFlow.VolumeDichotomy
