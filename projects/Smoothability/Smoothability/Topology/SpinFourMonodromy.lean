/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.SimplyConnected
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Covering
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Algebra.Group.Equiv.Opposite

/-!
# Actual Spin(4) covering monodromy

The actual quotient covering, existing simple connectivity and exact kernel inclusion
identify the fundamental group of SO(4) with the two-element group.

The second statement identifies the two-element invariant with the endpoint of any
continuous lift starting at `1`. Taking `a = Multiplicative.ofAdd 1` gives the endpoint
`spinGroup.negOne` by `realCliffordSpinDoubleCoverZero_inl_ofAdd_one`.

Remaining geometric work: turn oriented rank-four bundles on the two hemispheres of
the sphere into equatorial clutching loops, and prove that homotopic clutching loops
produce bundle isomorphisms. Neither assertion follows merely from this computation.
-/

public section
open TauCeti CliffordAlgebra unitInterval
noncomputable section

namespace Smoothability

local notation "Spin₄" => spinGroup (realCliffordForm 4 0)
local notation "SO₄" => QuadraticMap.specialOrthogonalGroup (realCliffordForm 4 0)
local notation "S₄" => realCliffordSpinDoubleCoverZero 4

/-- Based loops in the actual `SO(4)` are classified by the endpoint of their lift
through the actual Clifford Spin double cover. -/
def spinFourCoverMonodromyEquiv :
    FundamentalGroup SO₄ (1 : SO₄) ≃* Multiplicative (ZMod 2) := by
  letI : SimplyConnectedSpace Spin₄ :=
    simplyConnectedSpace_realCliffordSpinGroupZero 4 (by decide)
  let hp := isQuotientCoveringMap_realCliffordSpinDoubleCoverZero_rightHom 4
  let e : (S₄).rightHom ⁻¹' {(1 : SO₄)} := ⟨1, by simp⟩
  let k : Multiplicative (ZMod 2) ≃* (S₄).rightHom.ker :=
    (MonoidHom.ofInjective (S₄).inl_injective).trans
      (MulEquiv.subgroupCongr (S₄).range_inl_eq_ker_rightHom)
  exact (hp.fundamentalGroupEquiv e).trans
    ((MulEquiv.op k.symm).trans MulOpposite.opMulEquiv.symm)

/-- The classifier is normalized by the included copy of `Multiplicative (ZMod 2)`:
the invariant is `a` exactly when the lift starting at `1` ends at `(S₄).inl a`. -/
theorem spinFourCoverMonodromyEquiv_apply_eq_iff
    (γ : Path (1 : SO₄) 1) (Γ : C(I, Spin₄)) (a : Multiplicative (ZMod 2))
    (hproj : (S₄).rightHom ∘ Γ = γ) (hzero : Γ 0 = 1) :
    spinFourCoverMonodromyEquiv (.of (.mk γ)) = a ↔ Γ 1 = (S₄).inl a := by
  let : SimplyConnectedSpace Spin₄ :=
    simplyConnectedSpace_realCliffordSpinGroupZero 4 (by decide)
  let hp := isQuotientCoveringMap_realCliffordSpinDoubleCoverZero_rightHom 4
  let e : (S₄).rightHom ⁻¹' {(1 : SO₄)} := ⟨1, by simp⟩
  let k : Multiplicative (ZMod 2) ≃* (S₄).rightHom.ker :=
    (MonoidHom.ofInjective (S₄).inl_injective).trans
      (MulEquiv.subgroupCongr (S₄).range_inl_eq_ker_rightHom)
  change k.symm (hp.fundamentalGroupToMulOpposite e (.of (.mk γ))).unop = a ↔ _
  rw [k.symm_apply_eq]
  change (hp.fundamentalGroupToMulOpposite e (.of (.mk γ))).unop =
    (MulOpposite.op (k a)).unop ↔ _
  rw [MulOpposite.unop_inj, hp.fundamentalGroupToMulOpposite_apply_eq_iff,
    hp.isCoveringMap.monodromy_eq_apply_one hproj hzero]
  simpa [k, e, Subgroup.smul_def, MonoidHom.ofInjective_apply] using
    (eq_comm : (S₄).inl a = Γ 1 ↔ Γ 1 = (S₄).inl a)

end Smoothability
