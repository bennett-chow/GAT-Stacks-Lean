/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.Defs

/-! # Pulling back an explicit positive inner-product core

This construction preserves the original additive and module structures and
installs no replacement norm on either space.
-/

namespace InnerProductSpace.Core
variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F]

/-- Pull back a positive core along an injective linear map. -/
@[instance_reducible]
def comap (c : InnerProductSpace.Core 𝕜 F) (f : E →ₗ[𝕜] F) (hf : Function.Injective f) :
    InnerProductSpace.Core 𝕜 E where
  inner x y := c.inner (f x) (f y)
  conj_inner_symm x y := c.conj_inner_symm _ _
  re_inner_nonneg x := c.re_inner_nonneg _
  add_left x y z := by simp only [map_add, c.add_left]
  smul_left x y r := by simp only [map_smul, c.smul_left]
  definite x hx := hf ((c.definite (f x) hx).trans f.map_zero.symm)

/-- The pulled-back core is exactly the original inner product after the specified map. -/
theorem comap_inner (c : InnerProductSpace.Core 𝕜 F) (f : E →ₗ[𝕜] F)
    (hf : Function.Injective f) (x y : E) :
    (c.comap f hf).inner x y = c.inner (f x) (f y) := rfl

end InnerProductSpace.Core
