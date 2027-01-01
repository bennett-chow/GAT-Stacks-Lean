/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Normed.Operator.Banach

/-! A uniquely solvable bounded linear equation defines a bounded linear
solution operator. Continuity follows from the closed graph theorem. -/

noncomputable section
open Filter
open scoped Topology

namespace ContinuousLinearMap
variable {𝕜 X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- Unique solvability of `A y = B x` for every input constructs a unique
continuous linear solution operator between the two Banach spaces. No
inverse bound or continuity of the selected solutions is assumed. -/
theorem exists_unique_solution_operator
    (A : Y →L[𝕜] Z) (B : X →L[𝕜] Z)
    (hex : ∀ x : X, ∃! y : Y, A y = B x) :
    ∃! S : X →L[𝕜] Y, A.comp S = B := by
  choose f hf huniq using hex
  dsimp only at hf huniq
  let F : X →ₗ[𝕜] Y :=
    { toFun := f
      map_add' := fun x y => (huniq (x + y) (f x + f y)
        (by rw [map_add, hf, hf, map_add])).symm
      map_smul' := fun c x => (huniq (c • x) (c • f x)
        (by rw [map_smul, hf, map_smul])).symm }
  have hF : Continuous F := by
    apply F.continuous_of_seq_closed_graph
    intro u x y hu hv
    have hAy : A y = B x := tendsto_nhds_unique
      (A.continuous.tendsto y |>.comp hv)
      (by simpa only [Function.comp_def, F, LinearMap.coe_mk, AddHom.coe_mk, hf] using
        B.continuous.tendsto x |>.comp hu)
    exact huniq x y hAy
  let S : X →L[𝕜] Y := ⟨F, hF⟩
  have hS : A.comp S = B := by ext x; exact hf x
  refine ⟨S, hS, fun R hR => ?_⟩
  ext x
  apply huniq x (R x)
  exact congrArg (fun Q : X →L[𝕜] Z => Q x) hR
end ContinuousLinearMap
