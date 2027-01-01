import Mathlib.Topology.Compactness.Compact
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

/-! A compactness argument for locally uniform bounds with a monotone real constant. -/
open Set Filter
open scoped Topology BigOperators

/-- On a compact space, locally uniform bounds with a monotone nonnegative real constant
have one global constant. Empty spaces and empty finite subcovers are allowed. -/
theorem exists_uniform_nonneg_of_eventually_monotone
    {X : Type*} [TopologicalSpace X] [CompactSpace X] (P : ℝ → X → Prop)
    (hmono : ∀ x, Monotone (fun A => P A x))
    (hlocal : ∀ x, ∃ A ≥ 0, ∀ᶠ y in 𝓝 x, P A y) :
    ∃ A ≥ 0, ∀ x, P A x := by
  classical
  choose A hA hP using hlocal
  obtain ⟨s, _, hs⟩ := isCompact_univ.elim_nhds_subcover
    (fun x => {y | P (A x) y}) (fun x _ => hP x)
  refine ⟨∑ x ∈ s, A x, Finset.sum_nonneg (fun x _ => hA x), ?_⟩
  intro x
  obtain ⟨i, hi, hix⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact hmono x (Finset.single_le_sum (fun j _ => hA j) hi) hix
