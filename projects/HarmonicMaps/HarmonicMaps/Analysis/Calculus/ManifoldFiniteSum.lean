/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! # Vector-valued differentiation of finite sums on a manifold

The existing addition and sum-differentiability APIs supply the finite rule.
-/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff Topology BigOperators

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Differentiate a finite sum of vector-valued functions on a manifold. -/
theorem mvfderiv_fun_sum {ι : Type*} (s : Finset ι) (f : ι → M → F) {x : M}
    (hf : ∀ i ∈ s, MDifferentiableAt I 𝓘(𝕜, F) (f i) x) :
    mvfderiv I (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, mvfderiv I (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, mvfderiv_const]
  | @insert i s hi ih =>
      have hfi := hf i (Finset.mem_insert_self i s)
      have hfs : ∀ j ∈ s, MDifferentiableAt I 𝓘(𝕜, F) (f j) x :=
        fun j hj => hf j (Finset.mem_insert_of_mem hj)
      have hsum : MDifferentiableAt I 𝓘(𝕜, F)
          (fun y => ∑ j ∈ s, f j y) x := by
        have heqsum : (fun y => ∑ j ∈ s, f j y) = ∑ j ∈ s, f j := by
          funext y
          exact (Finset.sum_apply y s f).symm
        rw [heqsum]
        exact MDifferentiableAt.sum hfs
      have heq : (fun y => ∑ j ∈ insert i s, f j y) =
          (fun y => f i y + ∑ j ∈ s, f j y) := by
        funext y
        exact Finset.sum_insert hi
      rw [heq, mvfderiv_fun_add hfi hsum, ih hfs, Finset.sum_insert hi]

end
