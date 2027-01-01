/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConjugateSupportPair

/-! # Full support of a terminal kernel on a flow with singleton terminal slice -/

set_option autoImplicit false
open Set MeasureTheory Filter
open scoped Topology
namespace Bamler.MetricFlow
universe u
variable {I : Set ℝ}

/-- Intrinsic full support and a singleton terminal slice give full support of the terminal
kernel at every time, including the terminal Dirac measure. -/
theorem conjugateHeatKernelOfGreatest_fullSupport (F : MetricFlow.{u} I)
    {T : ℝ} (hT : IsGreatest I T) (x₀ : F.Slice ⟨T, hT.1⟩)
    (hF : ∀ s, F.sliceSupport s = univ)
    (hsingle : ∀ x : F.Slice ⟨T, hT.1⟩, x = x₀) :
    ∀ s, ((F.conjugateHeatKernelOfGreatest hT x₀).probability s :
      Measure (F.Slice s)).support = univ := by
  intro s
  by_cases hs : s = ⟨T, hT.1⟩
  · subst s
    rw [F.conjugateHeatKernelOfGreatest_probability_self]
    apply eq_univ_of_forall
    intro x
    rw [hsingle x]
    apply (Measure.mem_support_iff_forall x₀).mpr
    intro U hU
    rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
    exact zero_lt_one
  · have hle : s ≤ ⟨T, hT.1⟩ := hT.2 s.2
    exact (ConjugateHeatFlow.support_eq_sliceSupport F
      (F.conjugateHeatKernelOfGreatest hT x₀) s ⟨T, hT.1⟩
      (lt_of_le_of_ne hle hs)).trans (hF s)

end Bamler.MetricFlow
