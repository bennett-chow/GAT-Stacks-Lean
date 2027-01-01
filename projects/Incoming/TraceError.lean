/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted verification of integrability in the trace comparison.
-/
import MarkedTrace

/-! # Integrability of the scalar error on the resolution

Extend the scalar by zero outside the isomorphism open. A bound for
each individual time suffices for this step. Its size can depend on
the time.
-/

noncomputable section
open Set Filter MeasureTheory

namespace MMPCheck

/-- An integral of this absolute error is a genuine finite integral for
every finite Borel measure, even if the complement of the open has mass. -/
theorem trace_error_integrable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (Ω : TopologicalSpace.Opens Y) (f : Ω → ℝ) (u : Y → ℝ)
    (hf : Continuous f) (hu : Continuous u)
    {C D : ℝ} (hb : ∀ x, |f x| ≤ C) (hd : ∀ y, |u y| ≤ D)
    (μ : Measure Y) [IsFiniteMeasure μ] :
    let F := Function.extend (Subtype.val : Ω → Y) f (0 : Y → ℝ)
    Integrable (fun y => F y - u y) μ := by
  intro F
  have hm : Measurable F :=
    (MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet).measurable_extend
      hf.measurable measurable_const
  have hF (y : Y) : |F y| ≤ |C| := by
    by_cases hy : ∃ x : Ω, x.val = y
    · obtain ⟨x, rfl⟩ := hy
      unfold F
      rw [Subtype.val_injective.extend_apply]
      exact (hb x).trans (le_abs_self C)
    unfold F
    rw [Function.extend_apply' _ _ _ hy]
    simp
  refine Integrable.of_bound (hm.sub hu.measurable).aestronglyMeasurable
    (|C| + D) (ae_of_all _ ?_)
  intro y
  rw [Real.norm_eq_abs]
  exact (abs_sub _ _).trans (add_le_add (hF y) (hd y))

end MMPCheck
end
