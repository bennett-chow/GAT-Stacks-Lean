/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.VerticalCharts
import RicciFlow.Analysis.Elliptic.ProfileMesh

/-! # The data passed between successive time steps

Keep the same inclusion and the same spatial charts. The background
is allowed to change. The continuation outside the strip may be
arbitrary provided it repeats slices and respects the slope bound.
-/

open Set Function Filter

namespace MeasureTheory

variable {X Y I E : Type*} [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] {μ : Measure E} {U : I → Set E} {R L : ℝ} {J : E →L[ℝ] E}
  {b : I → E → E → ℝ} {ι : I → E → X} {v : X → ℝ → ℝ} {a : X → Y}

/-- A family of potentials on a fixed strip with a continuation
by repeated slices. The correction b belongs to the current node. -/
def IsStripFamily (μ : Measure E) (U : I → Set E) (R L : ℝ) (J : E →L[ℝ] E)
    (b : I → E → E → ℝ) (ι : I → E → X) (a : X → Y) (v : X → ℝ → ℝ) : Prop :=
  (∀ i, HasPositiveJointCurrent μ (U i) R J (b i) (fun x => v (ι i x))) ∧
    (∀ x r s, |v x r - v x s| ≤ L * |r - s|) ∧
    (∀ r, ∃ g : Y → ℝ, Continuous g ∧ ∀ x, g (a x) = v x r) ∧
    ∀ r, ∃ s, |s| ≤ R ∧ ∀ x, v x s = v x r

/-- The extension of each slice is continuous and the same parameter
estimate holds at every spatial mark. These imply joint continuity. -/
theorem IsStripFamily.continuous [TopologicalSpace X]
    (family : IsStripFamily μ U R L J b ι a v) (ca : Continuous a) :
    Continuous (uncurry v) := by
  apply Real.continuous_of_slice_slope (L := L)
  · intro r
    obtain ⟨g, cg, eq⟩ := family.2.2.1 r
    exact (cg.comp ca).congr (fun x => eq x)
  intro x r s
  rw [dist_comm, Real.dist_eq]
  exact family.2.1 x s r

/-- Local information at one preimage of each point suffices to
recover the vertical charts for the convexity test. -/
theorem IsStripFamily.vertical (family : IsStripFamily μ U R L J b ι a v)
    (ho : ∀ i, IsOpen (U i))
    (covers : ∀ x, ∃ i z, z ∈ U i ∧ ι i z = x ∧ b i z 0 = 0) :
    HasVerticalCharts μ R v := by
  intro x
  obtain ⟨i, z, hz, rfl, zero⟩ := covers x
  exact ⟨U i, z, J, b i, fun y => v (ι i y), ho i, hz, zero, family.1 i, fun _ _ => rfl⟩

end MeasureTheory
