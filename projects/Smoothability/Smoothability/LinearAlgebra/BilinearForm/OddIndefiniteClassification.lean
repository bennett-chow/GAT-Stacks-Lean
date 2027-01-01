/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.BilinearForm.PrimitiveIsotropy
public import Smoothability.LinearAlgebra.BilinearForm.IndefiniteUnitSplitting

/-!
# Integral diagonalization of odd indefinite perfect pairings

The induction removes one unit line and keeps an odd indefinite complement.
It never applies the indefinite induction hypothesis to a definite residual.
-/

public section

namespace LinearMap.BilinForm

universe u

private theorem odd_indefinite_diagonalization_aux (n : ℕ) :
    ∀ {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
      (B : LinearMap.BilinForm ℤ M) (_hB : B.IsSymm) [B.IsPerfPair],
      (∃ x : M, Odd (B x x)) → (∃ x : M, 0 < B x x) → (∃ x : M, B x x < 0) →
      Module.finrank ℤ M = n → B.HasUnitDiagonalization := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M _ _ _ B hB _ hodd hpos hneg hr
    by_cases h4 : n ≤ 4
    · exact B.hasUnitDiagonalization_of_odd_rank_le_four hB hodd (by omega)
    obtain ⟨e, he, hee⟩ := B.exists_primitive_isotropic_of_indefinite hB hpos hneg
    obtain ⟨u, v, hu, hv, huv, _⟩ :=
      hB.exists_orthogonal_unit_pair_of_isotropic he hee hodd
    obtain ⟨x, hx, hp, hn, ho⟩ :=
      hB.exists_unit_with_odd_indefinite_complement hu hv huv (by omega)
    let T := B.orthogonal (ℤ ∙ x)
    let C := B.restrict T
    let : Module.Free ℤ T := Submodule.free_of_isPrincipalIdealRing T
    let : Module.Finite ℤ T := inferInstance
    let : C.IsPerfPair := hB.isPerfPair_unitComplement x hx
    have hC : C.IsSymm := hB.restrict T
    have hTrank : Module.finrank ℤ T + 1 = n :=
      (hB.finrank_unitComplement_add_one x hx).trans hr
    have hdiag := ih (Module.finrank ℤ T) (by omega) C hC ho hp hn rfl
    exact (hdiag.line_prod _ hx).of_isometry (hB.integralUnitSplittingIsometry x hx)

/-- Every odd indefinite symmetric perfect integral form has a unit diagonal basis.
The isometry is integral and the represented-sign hypotheses refer to the original form. -/
theorem hasUnitDiagonalization_of_odd_indefinite
    {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (B : LinearMap.BilinForm ℤ M) (hB : B.IsSymm) [B.IsPerfPair]
    (hodd : ∃ x : M, Odd (B x x))
    (hpos : ∃ x : M, 0 < B x x) (hneg : ∃ x : M, B x x < 0) :
    B.HasUnitDiagonalization :=
  odd_indefinite_diagonalization_aux (Module.finrank ℤ M) B hB hodd hpos hneg rfl

end LinearMap.BilinForm
