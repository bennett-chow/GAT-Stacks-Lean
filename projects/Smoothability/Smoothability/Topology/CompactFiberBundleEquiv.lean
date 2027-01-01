/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CompactFiberBundle
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! # Topological recognition of compact-fibre bundles over the original base

A continuous bijection over the base from a compact-fibre bundle to a Hausdorff space with
continuous projection is a homeomorphism. The base need not be compact. Its compactly coherent
hypothesis includes Hausdorff locally compact and sequential bases, in particular manifolds.
-/

public section
noncomputable section
open Bundle Topology

namespace Smoothability
variable {B F Y : Type*} {E : B → Type*}
  [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace Y]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [CompactSpace F] [T2Space B] [CompactlyCoherentSpace B]

/-- A compact-fibre bundle has a proper projection over a Hausdorff compactly coherent base. -/
theorem isProperMap_bundle_proj : IsProperMap (π F E) :=
  isProperMap_iff_isCompact_preimage.mpr
    ⟨FiberBundle.continuous_proj F E, fun _ hK => isCompact_bundle_preimage hK⟩

variable [T2Space Y]

/-- Every continuous map over the original base from a compact-fibre bundle to a Hausdorff
space with continuous projection is proper. -/
theorem isProperMap_of_compactFiberBundle (f : C(TotalSpace F E, Y)) (p : C(Y, B))
    (hp : ∀ x, p (f x) = x.proj) : IsProperMap f := by
  apply isProperMap_of_comp_of_t2 f.continuous p.continuous
  have he : p ∘ f = π F E := funext hp
  rw [he]
  exact isProperMap_bundle_proj

/-- A continuous equivalence over the original base recognizes the actual bundle topology,
without requiring compactness of the whole base or total space. -/
@[expose] def homeomorphOfCompactFiberBundleEquiv (e : TotalSpace F E ≃ Y)
    (he : Continuous e) (p : C(Y, B)) (hp : ∀ x, p (e x) = x.proj) :
    TotalSpace F E ≃ₜ Y :=
  e.toHomeomorphOfContinuousClosed he
    (isProperMap_of_compactFiberBundle ⟨e, he⟩ p hp).isClosedMap

/-- The recognized homeomorphism retains the original equivalence on actual points. -/
theorem homeomorphOfCompactFiberBundleEquiv_apply (e : TotalSpace F E ≃ Y)
    (he : Continuous e) (p : C(Y, B)) (hp : ∀ x, p (e x) = x.proj) (x : TotalSpace F E) :
    homeomorphOfCompactFiberBundleEquiv e he p hp x = e x := rfl

/-- Its inverse also retains the supplied actual inverse, not a separately chosen inverse. -/
theorem homeomorphOfCompactFiberBundleEquiv_symm_apply (e : TotalSpace F E ≃ Y)
    (he : Continuous e) (p : C(Y, B)) (hp : ∀ x, p (e x) = x.proj) (y : Y) :
    (homeomorphOfCompactFiberBundleEquiv e he p hp).symm y = e.symm y := rfl

end Smoothability
