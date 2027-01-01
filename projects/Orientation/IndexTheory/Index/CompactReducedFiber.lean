import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Tactic.Linter
noncomputable section
open Set
namespace IndexTheory.Index.CompactReducedFiber
/-- A proved uniform bound on a genuine coefficient part and an actual compact
inclusion give compact closure of its image on each literal solution fiber. -/
theorem isCompact_closure_on_fiber {X F R E V : Type*}
    [Zero F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G : X → F) (f : X → R) (r : X → E) (J : E →L[ℝ] V)
    (hJ : IsCompactOperator J)
    (h : ∀ η, ∃ A : ℝ, 0 ≤ A ∧ ∀ x, G x = 0 → f x = η → ‖r x‖ ≤ A) :
    ∀ η, IsCompact (closure ((fun x => J (r x)) '' {x | G x = 0 ∧ f x = η})) := by
  intro η
  obtain ⟨A, _, hA⟩ := h η
  have hb : Bornology.IsBounded (r '' {x | G x = 0 ∧ f x = η}) :=
    isBounded_iff_forall_norm_le.mpr ⟨A, by
      rintro _ ⟨x, hx, rfl⟩
      exact hA x hx.1 hx.2⟩
  simpa only [Set.image_image,ContinuousLinearMap.coe_coe] using
    hJ.isCompact_closure_image_of_bounded (f := J.toLinearMap) hb
end IndexTheory.Index.CompactReducedFiber
#lint- only unusedArguments simpNF synTaut
