import Continuation.KirbySiebenmannE8CoreMatrix.Section
import Smoothability.Kummer.ResolutionSectionThomPullback

/-! The actual section at the port has degree minus two in the original positive complex winding. -/
noncomputable section
open CategoryTheory Set
namespace Smoothability.EightPlumbing
open Kummer

local instance windingLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
local notation "Pℂ" => TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ)
local notation "Rℤ" => ModuleCat.of ℤ ℤ

def markedFiber (i : Fin 8) : C(ℂ, ℂ) where
  toFun z := sectionLeft (baseCoord i 0) (baseCoord i z)
  continuous_toFun := by
    have hb : Continuous (baseCoord i) := by
      change Continuous (fun z : ℂ => (4 * (i.val : ℂ) + z) / 32)
      fun_prop
    exact ((Complex.continuous_conj.comp (hb.sub continuous_const)).pow 2).mul
      (continuous_resolutionSectionLeftFiber.comp hb)

theorem markedFiber_positive_factor (i : Fin 8) (z : ℂ) :
    ∃ a : ℝ, 0 < a ∧ markedFiber i z = (a : ℂ) * (starRingEnd ℂ z) ^ 2 := by
  let b := 1 + Complex.normSq (baseCoord i z)
  have hb : 0 < b := add_pos_of_pos_of_nonneg zero_lt_one (Complex.normSq_nonneg _)
  refine ⟨(1 / 32 : ℝ) ^ 2 * b⁻¹ ^ 2, by positivity, ?_⟩
  change (starRingEnd ℂ (baseCoord i z - baseCoord i 0)) ^ 2 *
      ((b : ℂ)⁻¹ ^ 2) = _
  rw [show baseCoord i z - baseCoord i 0 = z / 32 by dsimp [baseCoord]; ring]
  push_cast
  simp only [map_div₀, map_ofNat]
  ring

theorem markedFiber_maps (i : Fin 8) : MapsTo (markedFiber i) ({0}ᶜ : Set ℂ) {0}ᶜ := by
  intro z hz
  obtain ⟨a, ha, he⟩ := markedFiber_positive_factor i z
  change markedFiber i z ≠ 0
  rw [he]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne')
    (pow_ne_zero _ ((map_ne_zero _).mpr hz))

def markedFiberPair (i : Fin 8) : Pℂ ⟶ Pℂ :=
  TopPair.ofSubsetMap (TopCat.ofHom (markedFiber i)) (markedFiber_maps i)

theorem markedFiberPair_boundary (i : Fin 8) :
    complexLocalBoundaryMap (markedFiberPair i) = resolutionSectionBoundaryDirection := by
  ext z
  rw [markedFiberPair, complexLocalBoundaryMap_ofSubsetMap_apply]
  obtain ⟨a, ha, he⟩ := markedFiber_positive_factor i (z : ℂ)
  have hv : markedFiber i z = (a : ℂ) * (resolutionSectionBoundaryDirection z : ℂ) := by
    simpa only [resolutionSectionBoundaryDirection, ContinuousMap.coe_mk, Circle.coe_pow,
      Circle.coe_inv_eq_conj] using he
  change ‖markedFiber i z‖⁻¹ • markedFiber i z = (resolutionSectionBoundaryDirection z : ℂ)
  rw [hv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, Circle.norm_coe,
    mul_one, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ ha.ne']
  simp

theorem markedFiberPair_cohomology (i : Fin 8) (a : (Pℂ).singularCohomology Rℤ ℤ Rℤ 2) :
    TopPair.singularCohomologyMap (markedFiberPair i) 2 a = (-2 : ℤ) • a := by
  rw [complexLocalCohomologyMap_eq_winding, markedFiberPair_boundary,
    resolutionSectionBoundaryDirection_degree, Circle.degree_expLoop, mul_one]

end Smoothability.EightPlumbing
