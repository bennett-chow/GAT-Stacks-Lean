/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.Group.Action.End

/-! # Actions on the orbit quotient of a normal subgroup

The original group acts on the normal-subgroup orbit space, and the action
factors through its quotient group. Freeness of the original action passes to
the quotient-group action. These are actual quotient maps and actions.
-/

namespace MulAction
variable {G X : Type*} [Group G] [MulAction G X] (S : Subgroup G)

/-- The actual map from subgroup orbits to ambient-group orbits. -/
def orbitQuotientToAmbient : orbitRel.Quotient S X → orbitRel.Quotient G X :=
  Quotient.map' id (by rintro x y ⟨s, hs⟩; exact ⟨(s : G), hs⟩)

@[simp]
theorem orbitQuotientToAmbient_mk (x : X) :
    orbitQuotientToAmbient S (Quotient.mk'' x) = (Quotient.mk'' x : orbitRel.Quotient G X) := rfl

variable [S.Normal]

/-- The ambient group acts on the orbit space of a normal subgroup. -/
instance normalOrbitMulAction : MulAction G (orbitRel.Quotient S X) where
  smul g := Quotient.map' (g • ·) (by
    rintro x y ⟨s, hs⟩
    change (s : G) • y = x at hs
    refine ⟨⟨g * s * g⁻¹, (inferInstance : S.Normal).conj_mem s s.property g⟩, ?_⟩
    change (g * (s : G) * g⁻¹) • (g • y) = g • x
    simpa only [mul_smul, inv_smul_smul] using congrArg (g • ·) hs)
  one_smul q := Quotient.inductionOn q (fun x => congrArg Quotient.mk'' (one_smul G x))
  mul_smul g h q := Quotient.inductionOn q
    (fun x => congrArg Quotient.mk'' (mul_smul g h x))

@[simp]
theorem smul_normalOrbit_mk (g : G) (x : X) :
    g • (Quotient.mk'' x : orbitRel.Quotient S X) = Quotient.mk'' (g • x) := rfl

/-- Every element of the normal subgroup acts trivially on its orbit space. -/
theorem subgroup_smul_normalOrbit (s : S) (q : orbitRel.Quotient S X) : (s : G) • q = q := by
  induction q using Quotient.inductionOn with | h x =>
    exact Quotient.sound ⟨s, rfl⟩

/-- The factored action of the quotient group on the normal-subgroup orbit space. -/
instance quotientNormalOrbitMulAction : MulAction (G ⧸ S) (orbitRel.Quotient S X) :=
  ofEndHom <| QuotientGroup.lift S (toEndHom : G →* Function.End (orbitRel.Quotient S X))
    (fun g hg => by funext q; exact subgroup_smul_normalOrbit S ⟨g, hg⟩ q)

@[simp]
theorem quotient_smul_normalOrbit (g : G) (q : orbitRel.Quotient S X) :
    (g : G ⧸ S) • q = g • q := rfl

@[simp]
theorem orbitQuotientToAmbient_smul (g : G ⧸ S) (q : orbitRel.Quotient S X) :
    orbitQuotientToAmbient S (g • q) = orbitQuotientToAmbient S q := by
  induction g using Quotient.inductionOn with | h g =>
  induction q using Quotient.inductionOn with | h x =>
  exact Quotient.sound ⟨g, rfl⟩

/-- Fibers of the subgroup-to-ambient projection are exactly quotient-group orbits. -/
theorem orbitQuotientToAmbient_eq_iff (q r : orbitRel.Quotient S X) :
    orbitQuotientToAmbient S q = orbitQuotientToAmbient S r ↔
      q ∈ orbit (G ⧸ S) r := by
  constructor
  · intro heq
    induction q using Quotient.inductionOn with | h x =>
    induction r using Quotient.inductionOn with | h y =>
    obtain ⟨g, hg⟩ := Quotient.exact heq
    exact ⟨(g : G ⧸ S), congrArg Quotient.mk'' hg⟩
  · rintro ⟨g, rfl⟩
    exact orbitQuotientToAmbient_smul S g r

/-- Freeness descends to the quotient group action. -/
instance quotientNormalOrbit_isCancelSMul [IsCancelSMul G X] :
    IsCancelSMul (G ⧸ S) (orbitRel.Quotient S X) where
  right_cancel' g h q heq := by
    induction g using Quotient.inductionOn with | h g =>
    induction h using Quotient.inductionOn with | h h =>
    induction q using Quotient.inductionOn with | h x =>
    obtain ⟨s, hs⟩ := Quotient.exact heq
    change (s : G) • (h • x) = g • x at hs
    have he : (s : G) * h = g := IsCancelSMul.right_cancel _ _ x (by
      simpa only [mul_smul] using hs)
    rw [← he]
    change ((s : G) : G ⧸ S) * (h : G ⧸ S) = (h : G ⧸ S)
    rw [(QuotientGroup.eq_one_iff _).mpr s.property, one_mul]

end MulAction
