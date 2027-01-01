/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! # Uniform density of smooth real functions on a compact manifold -/

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace ContMDiffMap

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- The canonical inclusion of smooth scalar functions into continuous ones,
retaining its linear structure. -/
def toContinuousMapLinear : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C(M, ℝ) where
  toFun f := f
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl

/-- Evaluation of the canonical inclusion does not change the function. -/
theorem toContinuousMapLinear_apply (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    toContinuousMapLinear f x = f x := rfl

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

/-- Smooth real functions are dense in the supremum norm on a compact manifold.
The proof uses smooth bump functions and the real Stone--Weierstrass theorem. -/
theorem denseRange_toContinuousMapLinear :
    DenseRange (toContinuousMapLinear (I := I) (M := M)) := by
  let A : Subalgebra ℝ C(M, ℝ) :=
    { carrier := {f | ContMDiff I 𝓘(ℝ, ℝ) ∞ (f : M → ℝ)}
      mul_mem' := fun hf hg => hf.mul hg
      add_mem' := fun hf hg => hf.add hg
      algebraMap_mem' := fun _ => contMDiff_const }
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hn : ({y}ᶜ : Set M) ∈ 𝓝 x := isClosed_singleton.isOpen_compl.mem_nhds hxy
    obtain ⟨χ, _, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp hn
    have hy : χ y = 0 := by
      apply Function.notMem_support.mp
      intro hs
      exact hχ (subset_tsupport χ hs) (mem_singleton y)
    refine ⟨χ, ⟨⟨χ, χ.contMDiff.continuous⟩, χ.contMDiff, rfl⟩, ?_⟩
    rw [χ.eq_one, hy]
    exact one_ne_zero
  have hcl := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have he : Set.range (toContinuousMapLinear (I := I) (M := M)) = (A : Set C(M, ℝ)) := by
    ext f
    constructor
    · rintro ⟨u, rfl⟩
      exact u.contMDiff
    · intro hf
      exact ⟨⟨f, hf⟩, rfl⟩
  rw [DenseRange, dense_iff_closure_eq, he]
  change (A.topologicalClosure : Set C(M, ℝ)) = univ
  rw [hcl]
  rfl

end ContMDiffMap
