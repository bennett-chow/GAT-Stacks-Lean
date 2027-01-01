/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! # Residue parameters for finite-order circle elements -/

namespace ZMod

/-- Every circle element killed by the positive power `d` is a standard residue character. -/
theorem exists_toCircle_eq_of_pow_eq_one {d : ℕ} [NeZero d] (z : Circle)
    (hz : z ^ d = 1) : ∃ k : ZMod d, toCircle k = z := by
  let r : rootsOfUnity d Circle := ⟨toUnits z, by
    rw [mem_rootsOfUnity']
    exact hz⟩
  obtain ⟨k, hk⟩ := (bijective_rootsOfUnityAddChar d).surjective r
  exact ⟨k, congrArg (fun t : rootsOfUnity d Circle => (t.val : Circle)) hk⟩

end ZMod
