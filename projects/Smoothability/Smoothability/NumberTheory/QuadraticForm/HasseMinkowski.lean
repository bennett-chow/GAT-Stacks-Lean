/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.NumberTheory.QuadraticForm.TernaryLocalGlobal
public import TauCeti.NumberTheory.QuadraticForm.Global.Quaternary
public import TauCeti.NumberTheory.QuadraticForm.Global.HigherRank

/-!
# Hasse--Minkowski isotropy in ranks at least three

The ternary case follows from Brauer localization. Tau Ceti supplies the
quaternary reduction over quadratic number fields and the higher-rank induction.
-/

public section

open TauCeti

namespace QuadraticForm

private theorem presented_local_global_aux (n : ℕ) :
    ∀ (K : Type) [Field K] [NumberField K] (p : RegularFormPresentation K),
      p.1 = n → 3 ≤ n → (presentedForm p).IsLocallyIsotropic →
      ¬(presentedForm p).Anisotropic := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro K _ _ p hp h3 hloc
    let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    by_cases hn3 : n = 3
    · exact not_anisotropic_presented_ternary_of_isLocallyIsotropic p (hp.trans hn3) hloc
    by_cases hn4 : n = 4
    · exact not_anisotropic_of_isLocallyIsotropic_quaternary (nondegenerate_presentedForm p)
        (by simpa using hp.trans hn4) hloc
        (fun L _ _ q hq h => not_anisotropic_presented_ternary_of_isLocallyIsotropic q hq h)
    apply not_anisotropic_of_isLocallyIsotropic_of_five_le_finrank
      (nondegenerate_presentedForm p) (by simpa using (show 5 ≤ p.1 by omega)) hloc
    intro q hq hqLoc
    have hqrank : q.1 + 1 = n := by simpa [hp] using hq
    exact ih q.1 (by omega) K q rfl (by omega) hqLoc

/-- A regular quadratic form of rank at least three over a number field is
isotropic if it is isotropic at every finite and real place. -/
theorem not_anisotropic_of_isLocallyIsotropic_of_three_le
    {K : Type} [Field K] [NumberField K]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) (h3 : 3 ≤ Module.finrank K V)
    (hloc : Q.IsLocallyIsotropic) : ¬Q.Anisotropic := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨p, hp⟩ := exists_presentedForm_equivalent Q hQ
  have hr : p.1 = Module.finrank K V := by
    obtain ⟨e⟩ := hp
    simpa using e.toLinearEquiv.finrank_eq.symm
  rw [hp.anisotropic_iff]
  exact presented_local_global_aux p.1 K p rfl (by omega)
    ((QuadraticForm.QuadraticMap.Equivalent.isLocallyIsotropic_iff hp).mp hloc)

end QuadraticForm
