/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.SpinorHermitianPairing
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Pointwise uniqueness from the original compact Hermitian tests -/

public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff Topology Matrix

namespace Smoothability.PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- A continuous original spinor-valued function on an open set is zero there
if its original Hermitian pairing against every compact smooth test vanishes. -/
theorem eqOn_zero_of_integral_spinorHermitian_tests
    (μ : Measure F) [IsAddHaarMeasure μ] (Ω : Set F) (ho : IsOpen Ω)
    (f : F → S) (hf : ContinuousOn f Ω)
    (ht : ∀ φ : F → S, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → (∫ x, spinorHermitian (φ x) (f x) ∂μ) = 0) :
    Set.EqOn f 0 Ω := by
  have hcoord (i : Fin 4) : Set.EqOn (fun x => f x i) (0 : F → ℂ) Ω := by
    have hfi : ContinuousOn (fun x => f x i) Ω :=
      (continuous_apply i).comp_continuousOn hf
    have hae : ∀ᵐ x ∂μ, x ∈ Ω → f x i = 0 := by
      apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (hfi.locallyIntegrableOn ho.measurableSet)
      intro η hη hc hs
      let φ : F → S := fun x => η x • (Pi.single i 1 : S)
      have hφ : ContDiff ℝ ∞ φ := hη.smul_const _
      have hcφ : HasCompactSupport φ := hc.smul_right
      have hsφ : tsupport φ ⊆ Ω :=
        (tsupport_smul_subset_left η (fun _ => (Pi.single i 1 : S))).trans hs
      have htest := ht φ hφ hcφ hsφ
      have he (x : F) : spinorHermitian (φ x) (f x) = η x • f x i := by
        change spinorHermitian (η x • (Pi.single i 1 : S)) (f x) = η x • f x i
        calc
          spinorHermitian (η x • (Pi.single i 1 : S)) (f x) =
              η x • spinorHermitian (Pi.single i 1 : S) (f x) := by
            change spinorHermitianRealCLM (η x • (Pi.single i 1 : S)) (f x) =
              η x • spinorHermitianRealCLM (Pi.single i 1 : S) (f x)
            rw [map_smul, _root_.smul_apply]
          _ = η x • f x i := by
            congr 1
            change star (Pi.single i (1 : ℂ)) ⬝ᵥ f x = f x i
            simp only [Pi.star_single, star_one, single_dotProduct, one_mul]
      simpa only [he] using htest
    exact Measure.eqOn_open_of_ae_eq
      ((ae_restrict_iff' ho.measurableSet).mpr hae) ho hfi continuousOn_const
  intro x hx
  funext i
  exact hcoord i hx

end Smoothability.PositiveCliffordQuaternionic
