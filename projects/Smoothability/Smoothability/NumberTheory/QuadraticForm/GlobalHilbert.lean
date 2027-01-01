/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula
public import TauCeti.FieldTheory.GaloisCohomology.MuTwo.LocalSymbol
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.BaseChange
public import TauCeti.NumberTheory.QuadraticForm.Global.ArchimedeanSymbol

/-!
# The local-to-global norm principle for quadratic Hilbert symbols

The proof uses the actual injective Brauer localization map and the Kummer-cup
class of the two units. Complex places vanish automatically. This is the
ternary input for Hasse--Minkowski, not an additional assumed theorem.
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace

namespace TauCeti

variable {K : Type} [Field K] [NumberField K]

/-- If the quadratic Hilbert symbol is one at every finite and real place, the
norm equation already has a solution over the number field. -/
theorem hilbertSymbol_eq_one_of_forall_local (a b : Kˣ)
    (hfinite : ∀ v : HeightOneSpectrum (𝓞 K),
      hilbertSymbol (v.unitAtFinitePlace a) (v.unitAtFinitePlace b) = 1)
    (hreal : ∀ w : {w : InfinitePlace K // w.IsReal},
      hilbertSymbol (unitAtRealPlace w a) (unitAtRealPlace w b) = 1) :
    hilbertSymbol a b = 1 := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have hζ : IsPrimitiveRoot (-1 : K) 2 := .neg_one 0 (by decide)
  apply (kummerBrauerClass_eq_zero_iff_hilbertSymbol_eq_one hζ a b).mp
  apply ClassFieldTheory.brLocalization_injective K
  rw [map_zero]
  apply Prod.ext
  · apply DFinsupp.ext
    intro v
    have : CharZero (v.adicCompletion K) :=
      charZero_of_injective_algebraMap (algebraMap K _).injective
    let : Invertible (2 : v.adicCompletion K) := invertibleOfNonzero two_ne_zero
    simp only [ClassFieldTheory.brLocalization_fst_apply, Prod.fst_zero, DFinsupp.zero_apply]
    rw [ClassFieldTheory.brBaseChange_kummerBrauerClass]
    apply (kummerBrauerClass_eq_zero_iff_hilbertSymbol_eq_one _ _ _).mpr
    have hmap (x : Kˣ) : Units.map (algebraMap K (v.adicCompletion K) : K →*
        v.adicCompletion K) x = v.unitAtFinitePlace x := Units.ext (by simp)
    rw [hmap, hmap]
    exact hfinite v
  · funext w
    have : CharZero w.Completion :=
      charZero_of_injective_algebraMap (algebraMap K _).injective
    let : Invertible (2 : w.Completion) := invertibleOfNonzero two_ne_zero
    simp only [ClassFieldTheory.brLocalization_snd_apply, Prod.snd_zero, Pi.zero_apply]
    rw [ClassFieldTheory.brBaseChange_kummerBrauerClass]
    apply (kummerBrauerClass_eq_zero_iff_hilbertSymbol_eq_one _ _ _).mpr
    rcases w.isReal_or_isComplex with hw | hw
    · exact (hilbertSymbol_completion_eq_unitAtRealPlace ⟨w, hw⟩ a b).trans (hreal ⟨w, hw⟩)
    · exact hilbertSymbol_completion_eq_one_of_isComplex hw _ _

end TauCeti
