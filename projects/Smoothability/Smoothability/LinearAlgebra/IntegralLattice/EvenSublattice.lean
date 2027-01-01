/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Characteristic.EvenSublattice
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Sum

/-!
# Intrinsic even sublattices and isometries

The even sublattice is defined by norm parity on the actual integral carrier.
It is functorial under integral isometries and commutes with an orthogonal
summand whose form is already even.
-/

public section

namespace TauCeti.IntegralLattice

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- Ambient membership in the even sublattice is integral-carrier membership
and evenness of the actual rational norm. -/
theorem mem_evenSublattice_carrier_iff_norm (L : IntegralLattice V) (x : V) :
    x ∈ L.evenSublattice.carrier ↔
      x ∈ L.carrier ∧ ∃ n : ℤ, L.form x x = 2 * (n : ℚ) := by
  constructor
  · intro hx
    have hxL := L.evenSublattice_carrier_le hx
    refine ⟨hxL, ?_⟩
    simpa only [norm_apply] using (L.even_integralNorm_iff ⟨x, hxL⟩).mp
      ((L.mem_evenSublattice_carrier_iff ⟨x, hxL⟩).mp hx)
  · rintro ⟨hxL, hn⟩
    exact (L.mem_evenSublattice_carrier_iff ⟨x, hxL⟩).mpr
      ((L.even_integralNorm_iff ⟨x, hxL⟩).mpr (by simpa only [norm_apply] using hn))

/-- An integral isometry restricts to the intrinsic even sublattices, with the
same rational ambient isometry. -/
noncomputable def Isometry.evenSublattice {L : IntegralLattice V} {M : IntegralLattice W}
    (e : Isometry L M) : Isometry L.evenSublattice M.evenSublattice where
  toIsometryEquiv :=
    { toLinearEquiv := e.toLinearEquiv
      map_app' x y := by
        simp only [evenSublattice_form]
        exact e.map_app x y }
  map_carrier := by
    ext y
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      change e x ∈ M.evenSublattice.carrier
      rw [mem_evenSublattice_carrier_iff_norm, e.apply_mem_carrier_iff, e.map_app]
      exact (L.mem_evenSublattice_carrier_iff_norm x).mp hx
    · intro hy
      obtain ⟨x, rfl⟩ := e.surjective y
      refine ⟨x, ?_, rfl⟩
      change e x ∈ M.evenSublattice.carrier at hy
      rw [mem_evenSublattice_carrier_iff_norm, e.apply_mem_carrier_iff, e.map_app] at hy
      exact (L.mem_evenSublattice_carrier_iff_norm x).mpr hy

@[simp]
theorem Isometry.evenSublattice_apply {L : IntegralLattice V} {M : IntegralLattice W}
    (e : Isometry L M) (x : V) : e.evenSublattice x = e x := by
  rfl

@[simp]
theorem Isometry.evenSublattice_refl (L : IntegralLattice V) :
    (Isometry.refl L).evenSublattice = Isometry.refl L.evenSublattice := by
  apply Isometry.ext
  intro x
  simp only [evenSublattice_apply, refl_apply]

@[simp]
theorem Isometry.evenSublattice_symm {L : IntegralLattice V} {M : IntegralLattice W}
    (e : Isometry L M) : e.symm.evenSublattice = e.evenSublattice.symm := by
  apply Isometry.ext
  intro x
  apply (EquivLike.injective e)
  rw [evenSublattice_apply, e.apply_symm_apply]
  exact (show e (e.evenSublattice.symm x) = x by
    simpa only [evenSublattice_apply] using e.evenSublattice.apply_symm_apply x).symm

/-- Restricting an isometry composite to the even cores commutes with composition. -/
theorem Isometry.evenSublattice_trans {U : Type*} [AddCommGroup U] [Module ℚ U]
    {L : IntegralLattice V} {M : IntegralLattice W} {N : IntegralLattice U}
    (e : Isometry L M) (f : Isometry M N) :
    (e.trans f).evenSublattice = e.evenSublattice.trans f.evenSublattice := by
  apply Isometry.ext
  intro x
  simp only [evenSublattice_apply, trans_apply]

/-- The even sublattice of a sum with an even first factor is the sum of that
factor and the even sublattice of the second factor, in the same ambient space. -/
theorem evenSublattice_orthogonalSum_of_isEven (C : IntegralLattice V) (L : IntegralLattice W)
    (hC : C.IsEven) :
    (C.orthogonalSum L).evenSublattice = C.orthogonalSum L.evenSublattice := by
  apply IntegralLattice.ext
  · ext x
    rw [mem_evenSublattice_carrier_iff_norm, orthogonalSum_carrier, Submodule.mem_prod,
      orthogonalSum_carrier, Submodule.mem_prod, mem_evenSublattice_carrier_iff_norm,
      orthogonalSum_form, orthogonalSumForm_apply]
    constructor
    · rintro ⟨⟨hxC, hxL⟩, n, hn⟩
      obtain ⟨c, hc⟩ := (C.isEven_iff_forall_norm.mp hC) ⟨x.1, hxC⟩
      refine ⟨hxC, hxL, n - c, ?_⟩
      rw [norm_apply] at hc
      push_cast
      linarith
    · rintro ⟨hxC, hxL, n, hn⟩
      obtain ⟨c, hc⟩ := (C.isEven_iff_forall_norm.mp hC) ⟨x.1, hxC⟩
      refine ⟨⟨hxC, hxL⟩, c + n, ?_⟩
      rw [norm_apply] at hc
      push_cast
      linarith
  · rw [evenSublattice_form, orthogonalSum_form, orthogonalSum_form]
    apply LinearMap.ext₂
    intro x y
    simp only [orthogonalSumForm_apply, evenSublattice_form]

end TauCeti.IntegralLattice
