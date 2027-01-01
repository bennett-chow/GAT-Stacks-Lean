/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Normed.Operator.Basic

/-! A uniform bound on preimages through an injective linear map constructs
a bounded linear lift, including when the input space is only seminormed. -/

noncomputable section

namespace ContinuousLinearMap

variable {𝕜 X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- Uniformly bounded preimages through an injective bounded linear map
give a unique bounded linear lift. No completeness of the input is needed. -/
theorem exists_unique_bounded_lift
    (J : Y →L[𝕜] Z) (B : X →L[𝕜] Z) (hJ : Function.Injective J)
    {C : ℝ} (hC : 0 ≤ C)
    (hex : ∀ x : X, ∃ y : Y, J y = B x ∧ ‖y‖ ≤ C * ‖x‖) :
    ∃! S : X →L[𝕜] Y, J.comp S = B ∧ ‖S‖ ≤ C := by
  choose f hf hbound using hex
  let F : X →ₗ[𝕜] Y :=
    { toFun := f
      map_add' := fun x y => hJ (by simp only [map_add, hf])
      map_smul' := fun c x => hJ (by simp only [map_smul, hf, RingHom.id_apply]) }
  let S := F.mkContinuous C hbound
  refine ⟨S, ⟨?_, S.opNorm_le_bound hC hbound⟩, fun R hR => ?_⟩
  · ext x
    exact hf x
  · apply ContinuousLinearMap.ext
    intro x
    apply hJ
    exact (congrArg (fun Q : X →L[𝕜] Z => Q x) hR.1).trans (hf x).symm

end ContinuousLinearMap
