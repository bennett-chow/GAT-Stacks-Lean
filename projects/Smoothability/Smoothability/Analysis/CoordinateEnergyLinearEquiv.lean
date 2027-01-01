/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Coordinate energy under a fixed continuous linear equivalence -/
public section
noncomputable section
open MeasureTheory Set
namespace ContinuousLinearEquiv
variable {E E' Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Transport both actual coordinate L2 components through a fixed linear
coordinate change. The measure is pushed forward, and all original norms remain. -/
theorem memLp_two_fderiv_comp_symm_energy (L : E ≃L[ℝ] E')
    {μ : Measure E} {K : Set E} {f : E → Y}
    (hf : MemLp f 2 (μ.restrict K))
    (hd : MemLp (fderiv ℝ f) 2 (μ.restrict K)) :
    let ν := (μ.map L).restrict (L '' K)
    MemLp (f ∘ L.symm) 2 ν ∧ MemLp (fderiv ℝ (f ∘ L.symm)) 2 ν ∧
      (∫ y, ‖(f ∘ L.symm) y‖ ^ 2 + ‖fderiv ℝ (f ∘ L.symm) y‖ ^ 2 ∂ν) ≤
        max 1 (‖L.symm.toContinuousLinearMap‖ ^ 2) *
          ∫ x in K, ‖f x‖ ^ 2 + ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  let e : E ≃ᵐ E' := L.toHomeomorph.toMeasurableEquiv
  let T : (E →L[ℝ] Y) →L[ℝ] (E' →L[ℝ] Y) :=
    (ContinuousLinearMap.compL ℝ E' E Y).flip L.symm.toContinuousLinearMap
  have hmap : (μ.map L).restrict (L '' K) = (μ.restrict K).map L := by
    change (μ.map e).restrict (e '' K) = (μ.restrict K).map e
    rw [e.restrict_map, e.injective.preimage_image]
  have hval : MemLp (f ∘ L.symm) 2 ((μ.restrict K).map L) := by
    apply e.memLp_map_measure_iff.mpr
    simpa only [Function.comp_def, e, Homeomorph.toMeasurableEquiv_coe,
      ContinuousLinearEquiv.coe_toHomeomorph, L.symm_apply_apply] using hf
  have hder : MemLp (fderiv ℝ (f ∘ L.symm)) 2 ((μ.restrict K).map L) := by
    apply e.memLp_map_measure_iff.mpr
    convert hd.continuousLinearMap_comp T using 1
    ext x
    simp only [Function.comp_apply, e, Homeomorph.toMeasurableEquiv_coe,
      ContinuousLinearEquiv.coe_toHomeomorph, L.symm.comp_right_fderiv,
      L.symm_apply_apply]
    rfl
  refine ⟨by simpa only [hmap] using hval, by simpa only [hmap] using hder, ?_⟩
  rw [show (μ.map L) = μ.map e from rfl, setIntegral_map_equiv]
  have hset : e ⁻¹' (L '' K) = K := L.injective.preimage_image K
  rw [hset]
  have hv := hf.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hi := hd.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hT := (hd.continuousLinearMap_comp T).integrable_norm_pow
    (by decide : (2 : ℕ) ≠ 0)
  simp only [Function.comp_apply, e, Homeomorph.toMeasurableEquiv_coe,
    ContinuousLinearEquiv.coe_toHomeomorph, L.symm.comp_right_fderiv,
    L.symm_apply_apply]
  calc
    _ ≤ ∫ x in K, max 1 (‖L.symm.toContinuousLinearMap‖ ^ 2) *
        (‖f x‖ ^ 2 + ‖fderiv ℝ f x‖ ^ 2) ∂μ := by
      apply integral_mono (hv.add hT) ((hv.add hi).const_mul _)
      intro x
      change ‖f x‖ ^ 2 + ‖(fderiv ℝ f x).comp L.symm.toContinuousLinearMap‖ ^ 2 ≤
        max 1 (‖L.symm.toContinuousLinearMap‖ ^ 2) * (‖f x‖ ^ 2 + ‖fderiv ℝ f x‖ ^ 2)
      have hn := ContinuousLinearMap.opNorm_comp_le
        (fderiv ℝ f x) L.symm.toContinuousLinearMap
      have hs : ‖(fderiv ℝ f x).comp L.symm.toContinuousLinearMap‖ ^ 2 ≤
          ‖L.symm.toContinuousLinearMap‖ ^ 2 * ‖fderiv ℝ f x‖ ^ 2 := by
        calc
          _ ≤ (‖fderiv ℝ f x‖ * ‖L.symm.toContinuousLinearMap‖) ^ 2 :=
            (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hn
          _ = _ := by ring
      have h1 := mul_le_mul_of_nonneg_right
        (le_max_left (1 : ℝ) (‖L.symm.toContinuousLinearMap‖ ^ 2)) (sq_nonneg ‖f x‖)
      have h2 := mul_le_mul_of_nonneg_right
        (le_max_right (1 : ℝ) (‖L.symm.toContinuousLinearMap‖ ^ 2))
        (sq_nonneg ‖fderiv ℝ f x‖)
      nlinarith
    _ = _ := integral_const_mul _ _

end ContinuousLinearEquiv
