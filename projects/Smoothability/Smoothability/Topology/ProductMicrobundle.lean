/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TopologicalMicrobundle

/-! # The original product section and projection

These are the fixed maps of the trivial microbundle on the original product.
No topology is changed and no nonempty base or model assumption is imposed.
-/

public section

open Set TopologicalSpace

namespace Smoothability

variable (P F : Type*) [TopologicalSpace P] [TopologicalSpace F]

/-- The original first projection of the product. -/
@[expose] def productProjectionMap : C(P × F, P) := ContinuousMap.fst

/-- The original zero section of the product. -/
@[expose] def productZeroSectionMap [Zero F] : C(P, P × F) :=
  (ContinuousMap.id P).prodMk (ContinuousMap.const P (0 : F))

variable [Zero F]

/-- The original product projection retracts the original zero section. -/
theorem productProjectionMap_zeroSection (p : P) :
    productProjectionMap P F (productZeroSectionMap P F p) = p := rfl

/-- The full original product is a genuine global microbundle chart. -/
@[expose] def productMicrobundleChart :
    TopologicalMicrobundleChart F (productZeroSectionMap P F) (productProjectionMap P F) where
  baseSet := ⊤
  chart := OpenPartialHomeomorph.refl (P × F)
  target_eq := by ext z; simp
  section_mem_source := fun _ _ => trivial
  chart_section := fun _ _ => rfl
  chart_fst := fun _ _ => rfl

/-- The original zero and projection maps form the trivial microbundle. -/
theorem isTopologicalMicrobundle_product :
    IsTopologicalMicrobundle F (productZeroSectionMap P F) (productProjectionMap P F) where
  projection_section := productProjectionMap_zeroSection P F
  locally_trivial := fun _ => ⟨productMicrobundleChart P F, trivial⟩

end Smoothability
