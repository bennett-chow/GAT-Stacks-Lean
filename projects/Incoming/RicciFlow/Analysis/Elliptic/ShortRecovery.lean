/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ShortComparison
import RicciFlow.Analysis.Elliptic.JointSmoothStep

/-! # Passing from shorter steps to nearby equations at the target length -/

open Set Filter

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X} {μ : Measure X}
  {h : ℝ} {v : X → ℝ} {R : ℝ → (X → ℝ) → (X → ℝ) → Prop}

/-- Each member of the class is bounded. No uniform bound on the
whole class is asked for. -/
def IsBoundedClass {X : Type*} (P : Set (X → ℝ)) : Prop :=
  ∀ u ∈ P, ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |u x| ≤ B

/-- One half step supplies the pair to which every short output is
compared. Its recovered input only has to be bounded relative to v. -/
theorem HasShortSolutions.anchor (short : HasShortSolutions P m μ h v R)
    (hm : IsLocalFixedMass P m) (bd : IsBoundedClass P) (hh : 0 < h) :
    ∃ (b w : X → ℝ) (B : ℝ), Continuous b ∧ SolvesExponentialStep P m μ h b w ∧
      0 ≤ B ∧ (∀ x, |w x| ≤ B) ∧ ∀ x, |b x - v x| ≤ 1 + B := by
  have half : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨a, w, ha, err, node, _⟩ := short (1 / 2) half le_rfl
  obtain ⟨B, hb, hw⟩ := bd _ node.1
  refine ⟨_, w, B, ?_, node.restore hh (by norm_num), hb, hw, fun x => ?_⟩
  · exact (ha.sub (continuous_const.mul (hm.continuous _ node.1))).div_const _
  · simpa only [show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul] using
      abs_restoredInput_sub_le half le_rfl (err x) (hw x)

variable [OpensMeasurableSpace X] [μ.IsOpenPosMeasure]

/-- Recover a nearby solution at exactly h. Keep the original equation
and geometric data at k for the same output. -/
theorem HasShortSolutions.recover (short : HasShortSolutions P m μ h v R)
    (hm : IsLocalFixedMass P m) (bd : IsBoundedClass P) (hh : 0 < h)
    {ε : ℝ} (he : 0 < ε) :
    ∃ b u : X → ℝ, Continuous b ∧ (∀ x, |b x - v x| ≤ ε) ∧
      SolvesExponentialStep P m μ h b u ∧
      ∃ (k : ℝ) (a : X → ℝ), 0 < k ∧ Continuous a ∧
        SolvesExponentialStep P m μ k a u ∧ R k a u := by
  obtain ⟨b, w, B, cb, base, hb, hw, err⟩ := short.anchor hm bd hh
  let D := 1 + (1 + B) + 2 * B
  have hd : 0 < D := by unfold D; positivity
  let t := min (1 / 2) (ε / (2 * (1 + D)))
  have ht : 0 < t := by unfold t; positivity
  have half : t ≤ 1 / 2 := min_le_left _ _
  have one : t < 1 := by linarith
  obtain ⟨a, u, ha, close, sol, geo⟩ := short t ht half
  have bound (x : X) : |u x| ≤ D := base.short_bound hm hh cb hw err ht half ha close sol x
  refine ⟨_, u, ?_, ?_, sol.restore hh one, _, a, mul_pos (sub_pos.mpr one) hh, ha, sol, geo⟩
  · exact (ha.sub (continuous_const.mul (hm.continuous _ sol.1))).div_const _
  · intro x
    apply (abs_restoredInput_sub_le ht half (close x) (bound x)).trans
    rw [mul_assoc, mul_left_comm]
    exact (le_div_iff₀ (by positivity : 0 < 2 * (1 + D))).mp (min_le_right _ _)

/-- Forget the retained data to get the usual approximation hypothesis. -/
theorem HasShortSolutions.dense (short : HasShortSolutions P m μ h v R)
    (hm : IsLocalFixedMass P m) (bd : IsBoundedClass P) (hh : 0 < h) :
    HasDenseStepAt P m μ h v := by
  intro ε he
  obtain ⟨b, u, cb, close, sol, _⟩ := short.recover hm bd hh he
  exact ⟨b, u, cb.measurable, Eventually.of_forall close, sol⟩

end MeasureTheory
