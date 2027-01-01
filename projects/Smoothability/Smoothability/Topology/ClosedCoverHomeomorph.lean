/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Topology.ClosedCoverPasting
/-! # Pasting homeomorphisms on two closed pieces. -/
public section
noncomputable section
open Set
namespace Homeomorph
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {s t : Set X} {u v : Set Y}
  (hs : IsClosed s) (ht : IsClosed t) (hc : s ∪ t = univ)
  (hu : IsClosed u) (hv : IsClosed v) (hd : u ∪ v = univ)
  (e : s ≃ₜ u) (f : t ≃ₜ v)
  (h : ∀ x (hx : x ∈ s ∩ t), (e ⟨x, hx.1⟩).val = (f ⟨x, hx.2⟩).val)
  (h' : ∀ y (hy : y ∈ u ∩ v), (e.symm ⟨y, hy.1⟩).val =
    (f.symm ⟨y, hy.2⟩).val)

/-- Compatible homeomorphisms and inverses paste over two closed covers. -/
@[expose] def glueClosedCover : X ≃ₜ Y := by
  let F := ContinuousMap.glueClosedCover hs ht hc
    ⟨fun x => (e x).val, continuous_subtype_val.comp e.continuous⟩
    ⟨fun x => (f x).val, continuous_subtype_val.comp f.continuous⟩ h
  let G := ContinuousMap.glueClosedCover hu hv hd
    ⟨fun y => (e.symm y).val, continuous_subtype_val.comp e.symm.continuous⟩
    ⟨fun y => (f.symm y).val, continuous_subtype_val.comp f.symm.continuous⟩ h'
  have Fl (x : s) : F x = (e x).val :=
    congrArg (fun k : C(s, Y) => k x)
      (ContinuousMap.glueClosedCover_restrict_left hs ht hc _ _ h)
  have Fr (x : t) : F x = (f x).val :=
    congrArg (fun k : C(t, Y) => k x)
      (ContinuousMap.glueClosedCover_restrict_right hs ht hc _ _ h)
  have Gl (y : u) : G y = (e.symm y).val :=
    congrArg (fun k : C(u, X) => k y)
      (ContinuousMap.glueClosedCover_restrict_left hu hv hd _ _ h')
  have Gr (y : v) : G y = (f.symm y).val :=
    congrArg (fun k : C(v, X) => k y)
      (ContinuousMap.glueClosedCover_restrict_right hu hv hd _ _ h')
  exact {
    toFun := F
    invFun := G
    left_inv := by
      intro x
      have hx : x ∈ s ∪ t := hc.symm ▸ mem_univ x
      rcases hx with hx | hx
      · rw [Fl ⟨x, hx⟩, Gl, e.symm_apply_apply]
      · rw [Fr ⟨x, hx⟩, Gr, f.symm_apply_apply]
    right_inv := by
      intro y
      have hy : y ∈ u ∪ v := hd.symm ▸ mem_univ y
      rcases hy with hy | hy
      · rw [Gl ⟨y, hy⟩, Fl, e.apply_symm_apply]
      · rw [Gr ⟨y, hy⟩, Fr, f.apply_symm_apply]
    continuous_toFun := F.continuous
    continuous_invFun := G.continuous }

/-- The pasted homeomorphism agrees with the specified first piece. -/
theorem glueClosedCover_apply_left (x : s) :
    glueClosedCover hs ht hc hu hv hd e f h h' x = (e x).val :=
  congrArg (fun k : C(s, Y) => k x)
    (ContinuousMap.glueClosedCover_restrict_left hs ht hc _ _ h)

/-- The pasted homeomorphism agrees with the specified second piece. -/
theorem glueClosedCover_apply_right (x : t) :
    glueClosedCover hs ht hc hu hv hd e f h h' x = (f x).val :=
  congrArg (fun k : C(t, Y) => k x)
    (ContinuousMap.glueClosedCover_restrict_right hs ht hc _ _ h)

end Homeomorph
