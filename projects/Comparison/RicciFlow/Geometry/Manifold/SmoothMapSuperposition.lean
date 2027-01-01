/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothMapOperations

/-!
# Smooth scalar superposition on open target domains

The range condition is a genuine subtype of the existing smooth functions.
Continuity uses local target-domain derivatives, without a global extension.
-/

noncomputable section
open Set
open scoped Manifold ContDiff

namespace SmoothMapTopology

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Existing smooth functions whose values belong to the given set. -/
abbrev RangeIn (U : Set ℝ) :=
  {u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ // ∀ x, u x ∈ U}

variable {E M}

/-- Actual composition with a scalar function smooth on its prescribed target domain. -/
def superposition {U : Set ℝ} (F : ℝ → ℝ) (hF : ContDiffOn ℝ ∞ F U)
    (u : RangeIn E M U) : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ :=
  ⟨F ∘ u.val, hF.contMDiffOn.comp_contMDiff u.val.contMDiff u.property⟩

/-- The open-domain producer has the literal pointwise composition value. -/
@[simp] theorem superposition_apply {U : Set ℝ} (F : ℝ → ℝ)
    (hF : ContDiffOn ℝ ∞ F U) (u : RangeIn E M U) (x : M) :
    superposition F hF u x = F (u.val x) := rfl

variable [FiniteDimensional ℝ E]

/-- Fixed smooth-on-open-domain composition is continuous on the actual range subtype. -/
theorem continuous_superposition {U : Set ℝ} (hU : IsOpen U) (F : ℝ → ℝ)
    (hF : ContDiffOn ℝ ∞ F U) :
    Continuous (superposition (E := E) (M := M) F hF) := by
  apply (continuous_iff_joint_chartJet _).mpr
  intro e n
  exact continuous_iteratedFDerivWithin_comp_left e.val.open_target hU hF
    (fun u : RangeIn E M U => contDiffOn_chart e u.val)
    (fun u _ _ => u.property _)
    (fun j => (continuous_iff_joint_chartJet Subtype.val).mp continuous_subtype_val e j) n

/-- Open-domain superposition preserves arbitrary continuously parametrized families. -/
theorem continuous_superposition_of_continuous {U : Set ℝ} (hU : IsOpen U)
    (F : ℝ → ℝ) (hF : ContDiffOn ℝ ∞ F U) {P : Type*} [TopologicalSpace P]
    {u : P → RangeIn E M U} (hu : Continuous u) :
    Continuous (fun p => superposition F hF (u p)) :=
  (continuous_superposition hU F hF).comp hu

end SmoothMapTopology
