/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.IntegralLattice.OddIndefiniteUniqueness
public import Smoothability.LinearAlgebra.IntegralLattice.HyperbolicSplitting
public import Smoothability.LinearAlgebra.IntegralLattice.EvenStabilization

/-!
# Integral uniqueness of even indefinite unimodular lattices

Split a hyperbolic plane, compare the odd stabilizations of the two complements,
and use the intrinsic even-core extension theorem. The complements may be
definite or zero. No hyperbolic cancellation is used.
-/

public section

namespace TauCeti.IntegralLattice

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- Adding the odd split plane makes every integral lattice indefinite. -/
theorem isIndefinite_orthogonalSum_oddHyperbolicPlane (L : IntegralLattice V) :
    (L.orthogonalSum oddHyperbolicPlane).IsIndefinite := by
  rw [isIndefinite_iff_exists_pos_and_exists_neg]
  constructor
  · refine ⟨(0, ![1, 0]), ?_⟩
    simp [orthogonalSum_form, orthogonalSumForm_apply, oddHyperbolicPlane_form_apply]
  · refine ⟨(0, ![0, 1]), ?_⟩
    simp [orthogonalSum_form, orthogonalSumForm_apply, oddHyperbolicPlane_form_apply]

/-- Adding the odd split plane produces an odd lattice. -/
theorem not_isEven_orthogonalSum_oddHyperbolicPlane (L : IntegralLattice V) :
    ¬(L.orthogonalSum oddHyperbolicPlane).IsEven := by
  intro h
  exact not_isEven_oddHyperbolicPlane ((L.isEven_orthogonalSum_iff _).mp h).2

/-- Even indefinite unimodular lattices with equal inertia indices are integrally isometric. -/
theorem nonempty_isometry_of_even_indefinite (L : IntegralLattice V) (M : IntegralLattice W)
    (hLU : L.IsUnimodular) (hLI : L.IsIndefinite) (hLE : L.IsEven)
    (hMU : M.IsUnimodular) (hMI : M.IsIndefinite) (hME : M.IsEven)
    (hp : L.sigPos = M.sigPos) (hn : L.sigNeg = M.sigNeg) : Nonempty (Isometry L M) := by
  obtain ⟨S, hCE, hCU, ⟨e⟩⟩ := L.exists_even_unimodular_hyperbolic_splitting hLU hLI hLE
  obtain ⟨T, hDE, hDU, ⟨f⟩⟩ := M.exists_even_unimodular_hyperbolic_splitting hMU hMI hME
  let C := ofIntegralForm (L.integralForm.restrict S) (L.isSymm_integralForm.restrict S)
  let D := ofIntegralForm (M.integralForm.restrict T) (M.isSymm_integralForm.restrict T)
  have hCp : C.sigPos = D.sigPos := by
    have he := e.sigPos_eq
    have hf := f.sigPos_eq
    simp only [sigPos_orthogonalSum] at he hf
    change C.sigPos + hyperbolicPlane.sigPos = L.sigPos at he
    change D.sigPos + hyperbolicPlane.sigPos = M.sigPos at hf
    omega
  have hCn : C.sigNeg = D.sigNeg := by
    have he := e.sigNeg_eq
    have hf := f.sigNeg_eq
    simp only [sigNeg_orthogonalSum] at he hf
    change C.sigNeg + hyperbolicPlane.sigNeg = L.sigNeg at he
    change D.sigNeg + hyperbolicPlane.sigNeg = M.sigNeg at hf
    omega
  have hAU : (C.orthogonalSum oddHyperbolicPlane).IsUnimodular :=
    (isUnimodular_orthogonalSum_iff _ _).mpr ⟨hCU, isUnimodular_oddHyperbolicPlane⟩
  have hBU : (D.orthogonalSum oddHyperbolicPlane).IsUnimodular :=
    (isUnimodular_orthogonalSum_iff _ _).mpr ⟨hDU, isUnimodular_oddHyperbolicPlane⟩
  obtain ⟨g⟩ := (C.orthogonalSum oddHyperbolicPlane).nonempty_isometry_of_odd_indefinite
    (D.orthogonalSum oddHyperbolicPlane) hAU C.isIndefinite_orthogonalSum_oddHyperbolicPlane
    C.not_isEven_orthogonalSum_oddHyperbolicPlane hBU
    D.isIndefinite_orthogonalSum_oddHyperbolicPlane
    D.not_isEven_orthogonalSum_oddHyperbolicPlane
    (by simp only [sigPos_orthogonalSum, hCp]) (by simp only [sigNeg_orthogonalSum, hCn])
  exact ⟨e.symm.trans
    ((hyperbolicStabilizationIsometryOfOddStabilization C D hCE hCU hDE g).trans f)⟩

/-- Rank and integer signature classify even indefinite unimodular lattices up to
actual integral lattice isometry, at every indefinite signature. -/
theorem nonempty_isometry_of_even_indefinite_rank_signatureNumber
    (L : IntegralLattice V) (M : IntegralLattice W)
    (hLU : L.IsUnimodular) (hLI : L.IsIndefinite) (hLE : L.IsEven)
    (hMU : M.IsUnimodular) (hMI : M.IsIndefinite) (hME : M.IsEven)
    (hr : Module.finrank ℤ L = Module.finrank ℤ M)
    (hs : L.signatureNumber = M.signatureNumber) : Nonempty (Isometry L M) := by
  let : L.IsNondegenerate := ⟨hLU.nondegenerate⟩
  let : M.IsNondegenerate := ⟨hMU.nondegenerate⟩
  obtain ⟨hp, hn⟩ := L.inertia_eq_of_rank_signatureNumber_eq M hr hs
  exact L.nonempty_isometry_of_even_indefinite M hLU hLI hLE hMU hMI hME hp hn

end TauCeti.IntegralLattice
