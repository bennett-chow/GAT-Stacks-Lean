import IndexTheory.Index.BoundedInverseOfDense
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Tactic.Linter

/-!
# The Coulomb inverse from a lower bound and dense range

The S02 input of the literal SW theorems asks for a two-sided bounded inverse `T3` of the
completed Coulomb d⁺ `L : K4 → Z`. This file reduces it to the analytic estimate
`‖v‖ ≤ c · ‖L v‖` (`BoundedBelow L`) plus dense range:
- a bounded-below operator is injective, and its range is closed when the domain is complete;
- `exists_forall_inverse`: if `L` is bounded below and has dense range, then any property that
  holds for every two-sided inverse holds for some two-sided inverse;
- `denseRange_of_subset_closure`: dense range of a map into a subtype from a pointwise
  description of its values and a closure inclusion in the ambient space.
-/
noncomputable section
namespace IndexTheory.Index.CoulombInverseOfBound

/-- `L` is bounded below: `‖v‖ ≤ c · ‖L v‖` for some constant `c`. -/
def BoundedBelow {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) : Prop :=
  ∃ c : ℝ, ∀ v : X, ‖v‖ ≤ c * ‖L v‖

section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y)

/-- A bounded-below operator is injective. -/
theorem injective_of_boundedBelow (h : BoundedBelow L) : Function.Injective L := by
  obtain ⟨c, hc⟩ := h
  refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
  have h0 := hc v
  rw [hv, norm_zero, mul_zero] at h0
  exact norm_le_zero_iff.1 h0

/-- A bounded-below operator on a complete space has closed range. -/
theorem isClosed_range_of_boundedBelow [CompleteSpace X] (h : BoundedBelow L) :
    IsClosed (Set.range L) := by
  obtain ⟨c, hc⟩ := h
  have hA : AntilipschitzWith c.toNNReal L :=
    AddMonoidHomClass.antilipschitz_of_bound L fun v =>
      (hc v).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal c) (norm_nonneg _))
  exact hA.isClosed_range L.uniformContinuous

/-- **The Coulomb inverse from a lower bound and dense range.** If `L` is bounded below and has
dense range, then a property of every two-sided inverse holds for some two-sided inverse. -/
theorem exists_forall_inverse [CompleteSpace X] [CompleteSpace Y] (hb : BoundedBelow L)
    (hd : DenseRange L)
    (Φ : ∀ T3 : Y →L[ℝ] X, L.comp T3 = ContinuousLinearMap.id ℝ Y →
      T3.comp L = ContinuousLinearMap.id ℝ X → Prop)
    (h : ∀ T3 hr hl, Φ T3 hr hl) : ∃ T3, ∃ hr, ∃ hl, Φ T3 hr hl := by
  obtain ⟨T3, hr, hl⟩ := BoundedInverseOfDense.exists_inverse_of_injective_closed_dense L
    (injective_of_boundedBelow L hb) (isClosed_range_of_boundedBelow L hb) hd
  exact ⟨T3, hr, hl, h T3 hr hl⟩

/-- **Converse.** A two-sided inverse makes `L` bounded below, and it is unique, so a property
of some two-sided inverse holds for every two-sided inverse. -/
theorem boundedBelow_and_forall_of_exists
    (Φ : ∀ T3 : Y →L[ℝ] X, L.comp T3 = ContinuousLinearMap.id ℝ Y →
      T3.comp L = ContinuousLinearMap.id ℝ X → Prop)
    (h : ∃ T3, ∃ hr, ∃ hl, Φ T3 hr hl) : And (BoundedBelow L) (∀ T3 hr hl, Φ T3 hr hl) := by
  obtain ⟨T3, hr, hl, hΦ⟩ := h
  refine ⟨⟨‖T3‖, fun v => ?_⟩, fun T3' hr' hl' => ?_⟩
  · have hv : T3 (L v) = v := congrArg (fun F : X →L[ℝ] X => F v) hl
    calc ‖v‖ = ‖T3 (L v)‖ := by rw [hv]
      _ ≤ ‖T3‖ * ‖L v‖ := T3.le_opNorm _
  · have hT : T3' = T3 :=
      calc T3' = (T3.comp L).comp T3' := by rw [hl]; rfl
        _ = T3.comp (L.comp T3') := rfl
        _ = T3 := by rw [hr']; rfl
    subst hT
    exact hΦ

end

/-- Dense range of a map into a subtype, from a pointwise description of its values and a
closure inclusion in the ambient space. -/
theorem denseRange_of_subset_closure {X W : Type*} [TopologicalSpace W] {p : W → Prop}
    (L : X → Subtype p) (f : X → W) (hf : ∀ v, (L v : W) = f v)
    (hd : {w | p w} ⊆ closure (Set.range f)) : DenseRange L := by
  intro z
  apply closure_subtype.mpr
  have hr : ((↑) '' Set.range L : Set W) = Set.range f := by
    ext w
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨v, (hf v).symm⟩
    · rintro ⟨v, rfl⟩
      exact ⟨L v, ⟨v, rfl⟩, hf v⟩
  rw [hr]
  exact hd z.2

end IndexTheory.Index.CoulombInverseOfBound
#lint- only unusedArguments simpNF checkType synTaut
