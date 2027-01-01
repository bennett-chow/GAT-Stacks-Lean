/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.IntegralLattice.HyperbolicOverlattice
public import Smoothability.LinearAlgebra.IntegralLattice.UnimodularOverlattice

/-!
# Even unimodular overlattices of the stabilized even core

For every unimodular `C`, any even unimodular overlattice of `C ⊥ 2H`
with the same rational form is isometric to `C ⊥ H`. This is the precise
four-element-overlattice step used in even indefinite classification.
There is no definiteness or positive-rank hypothesis on `C`.
-/

public section

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Adjoining either half-axis gives two distinct lattices, even for a rank-zero left summand. -/
theorem orthogonalSum_hyperbolicAxis_injective (C : IntegralLattice V) :
    Function.Injective (fun i : Fin 2 => C.orthogonalSum (hyperbolicAxisOverlattice i)) := by
  intro i j hij
  have hright : hyperbolicAxisOverlattice i = hyperbolicAxisOverlattice j := by
    apply IntegralLattice.ext
    · ext x
      have h := congrArg (fun N : IntegralLattice (V × (Fin 2 → ℚ)) => (0, x) ∈ N.carrier) hij
      simpa only [orthogonalSum_carrier, Submodule.mem_prod, Submodule.zero_mem,
        true_and] using Iff.of_eq h
    · rw [hyperbolicAxisOverlattice_form, hyperbolicAxisOverlattice_form]
  fin_cases i <;> fin_cases j
  · rfl
  · exact (hyperbolicAxisOverlattice_zero_ne_one hright).elim
  · exact (hyperbolicAxisOverlattice_zero_ne_one hright.symm).elim
  · rfl

/-- The even unimodular overlattices of `C ⊥ 2H` are exactly the two half-axis extensions.
The index in `Fin 2` is unique, so the statement includes both exhaustiveness and distinctness. -/
theorem even_unimodular_overlattice_iff_unique_axis (C : IntegralLattice V)
    (hCE : C.IsEven) (hCU : C.IsUnimodular) (N : IntegralLattice (V × (Fin 2 → ℚ))) :
    (N.form = (C.orthogonalSum doubledHyperbolicPlane).form ∧
      (C.orthogonalSum doubledHyperbolicPlane).carrier ≤ N.carrier ∧
      N.IsEven ∧ N.IsUnimodular) ↔
      ∃! i : Fin 2, N = C.orthogonalSum (hyperbolicAxisOverlattice i) := by
  constructor
  · rintro ⟨hform, hle, hE, hU⟩
    let R := overlatticeRightFactor C doubledHyperbolicPlane N hform hle hCU
    obtain ⟨i, hi⟩ := exists_axis_of_even_unimodular_overlattice R
      (overlatticeRightFactor_form C doubledHyperbolicPlane N hform hle hCU)
      (carrier_le_overlatticeRightFactor C doubledHyperbolicPlane N hform hle hCU)
      (isEven_overlatticeRightFactor C doubledHyperbolicPlane N hform hle hCU hE)
      (isUnimodular_overlatticeRightFactor C doubledHyperbolicPlane N hform hle hCU hU)
    have hN : N = C.orthogonalSum (hyperbolicAxisOverlattice i) := by
      rw [← hi]
      exact (orthogonalSum_overlatticeRightFactor C doubledHyperbolicPlane N hform hle hCU).symm
    exact ⟨i, hN, fun j hj => orthogonalSum_hyperbolicAxis_injective C (hj.symm.trans hN)⟩
  · rintro ⟨i, rfl, _⟩
    refine ⟨?_, ?_, (C.isEven_orthogonalSum_iff _).mpr
      ⟨hCE, isEven_hyperbolicAxisOverlattice i⟩,
      (isUnimodular_orthogonalSum_iff C _).mpr ⟨hCU, isUnimodular_hyperbolicAxisOverlattice i⟩⟩
    · apply LinearMap.ext₂
      intro x y
      simp only [orthogonalSum_form, orthogonalSumForm_apply, hyperbolicAxisOverlattice_form]
    · intro x hx
      rw [orthogonalSum_carrier, Submodule.mem_prod] at hx ⊢
      exact ⟨hx.1, doubledHyperbolic_carrier_le_axis i hx.2⟩

/-- Every even unimodular overlattice of `C ⊥ 2H` is isometric to `C ⊥ H`
when `C` is unimodular. This works for definite and zero-rank `C` as well.
Evenness of `C` follows from its inclusion into the even overlattice. -/
noncomputable def evenOverlatticeHyperbolicIsometry (C : IntegralLattice V)
    (N : IntegralLattice (V × (Fin 2 → ℚ)))
    (hform : N.form = (C.orthogonalSum doubledHyperbolicPlane).form)
    (hle : (C.orthogonalSum doubledHyperbolicPlane).carrier ≤ N.carrier)
    (hC : C.IsUnimodular) (hE : N.IsEven) (hU : N.IsUnimodular) :
    Isometry (C.orthogonalSum hyperbolicPlane) N := by
  let R := overlatticeRightFactor C doubledHyperbolicPlane N hform hle hC
  have hRform : R.form = doubledHyperbolicPlane.form :=
    overlatticeRightFactor_form C doubledHyperbolicPlane N hform hle hC
  have hRle : doubledHyperbolicPlane.carrier ≤ R.carrier :=
    carrier_le_overlatticeRightFactor C doubledHyperbolicPlane N hform hle hC
  have hRE : R.IsEven :=
    isEven_overlatticeRightFactor C doubledHyperbolicPlane N hform hle hC hE
  have hRU : R.IsUnimodular :=
    isUnimodular_overlatticeRightFactor C doubledHyperbolicPlane N hform hle hC hU
  exact ((Isometry.refl C).orthogonalSum
    (hyperbolicIsometryOfEvenUnimodularOverlattice R hRform hRle hRE hRU)).trans
      (Isometry.ofEq (orthogonalSum_overlatticeRightFactor C doubledHyperbolicPlane N hform hle hC))

end TauCeti.IntegralLattice
