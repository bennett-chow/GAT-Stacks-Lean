/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.Derivatives.Cancellation
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Canonical Euclidean heat-kernel entropy

The already constructed pinned Euclidean kernel has exact potential mean n/2,
including dimension zero. This is not a general heat-kernel existence construction.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology

open Real
open scoped RealInnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.Euclidean
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private theorem baseHeat_sq_inner_integrable [Nontrivial V] (v : V) :
    Integrable (fun x : V => ⟪x, v⟫ ^ 2 * baseHeat x) := by
  have hD : Integrable (fun x : V => baseD2 v v x) := by
    have h := heatD2_int (V := V) (by norm_num : (0 : ℝ) < 1) v v
    change Integrable (fun x => heatD2 1 v v x) at h
    simpa [heatD2, heatScale] using! h
  convert (hD.const_mul 4).add ((baseHeat_int (V := V)).const_mul (2 * ⟪v, v⟫)) using 1
  ext x
  simp only [Pi.add_apply, baseD2]
  ring

private theorem integral_baseHeat_sq_inner [Nontrivial V] (v : V) :
    (∫ x : V, ⟪x, v⟫ ^ 2 * baseHeat x) = 2 * ⟪v, v⟫ := by
  have hD : (∫ x : V, baseD2 v v x) = 0 := by
    simpa [heatD2, heatScale] using integral_heatD2_zero (V := V)
      (by norm_num : (0 : ℝ) < 1) v v
  have heq : (fun x : V => baseD2 v v x) =
      fun x => (1 / 4 : ℝ) * (⟪x, v⟫ ^ 2 * baseHeat x) -
        (1 / 2 : ℝ) * ⟪v, v⟫ * baseHeat x := by
    funext x
    simp only [baseD2]
    ring
  rw [heq, integral_sub ((baseHeat_sq_inner_integrable v).const_mul _)
    ((baseHeat_int (V := V)).const_mul _), integral_const_mul,
    integral_const_mul, integral_baseHeat] at hD
  linarith

/-- The canonical Euclidean Gaussian has finite quadratic potential moment. -/
theorem baseHeat_potential_integrable :
    Integrable (fun x : V => (‖x‖ ^ 2 / 4) * baseHeat x) := by
  by_cases hV : Nontrivial V
  · let := hV
    let b := stdOrthonormalBasis ℝ V
    have hs : (fun x : V => ‖x‖ ^ 2 * baseHeat x) =
        fun x => ∑ i, ⟪x, b i⟫ ^ 2 * baseHeat x := by
      funext x
      rw [← Finset.sum_mul, b.sum_sq_inner_left]
    have hi : Integrable (fun x : V => ‖x‖ ^ 2 * baseHeat x) := by
      rw [hs]
      exact integrable_finsetSum _ fun i _ => baseHeat_sq_inner_integrable (b i)
    convert hi.div_const 4 using 1
    ext x
    ring
  · have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hV
    have hz (x : V) : x = 0 := Subsingleton.elim _ _
    simpa only [hz, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_mul]
      using! (integrable_zero V ℝ (volume : Measure V))

/-- The exact entropy potential mean of the canonical Euclidean Gaussian is n/2. -/
theorem integral_baseHeat_potential :
    (∫ x : V, (‖x‖ ^ 2 / 4) * baseHeat x) = (Module.finrank ℝ V : ℝ) / 2 := by
  by_cases hV : Nontrivial V
  · let := hV
    let b := stdOrthonormalBasis ℝ V
    have heq : (fun x : V => (‖x‖ ^ 2 / 4) * baseHeat x) =
        fun x => (∑ i, ⟪x, b i⟫ ^ 2 * baseHeat x) / 4 := by
      funext x
      rw [← Finset.sum_mul, b.sum_sq_inner_left]
      ring
    rw [heq, integral_div, integral_finsetSum _ (fun i _ => baseHeat_sq_inner_integrable (b i))]
    simp only [integral_baseHeat_sq_inner, real_inner_self_eq_norm_sq, b.norm_eq_one,
      one_pow, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hV
    have hz (x : V) : x = 0 := Subsingleton.elim _ _
    simp [hz, Module.finrank_zero_of_subsingleton]


omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The pinned canonical kernel has the standard Euclidean Gaussian formula. -/
theorem heatKernel_eq_gaussianFormula {t : ℝ} (ht : 0 < t) (z : V) :
    heatKernel t z = (4 * Real.pi * t) ^ (-(Module.finrank ℝ V : ℝ) / 2) *
      Real.exp (-‖z‖ ^ 2 / (4 * t)) := by
  have hsqrt : (Real.sqrt t) ^ Module.finrank ℝ V =
      t ^ ((Module.finrank ℝ V : ℝ) / 2) := by
    rw [Real.rpow_div_two_eq_sqrt _ ht.le, Real.rpow_natCast]
  unfold heatKernel heatScale baseHeat baseHeatMass
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
    Real.sq_sqrt ht.le, hsqrt]
  have he : -(4 : ℝ)⁻¹ * (t⁻¹ * ‖z‖ ^ 2) = -‖z‖ ^ 2 / (4 * t) := by ring
  rw [he]
  have hpi : Real.pi / (4 : ℝ)⁻¹ = 4 * Real.pi := by ring
  rw [hpi, ← mul_assoc]
  congr 1
  rw [neg_div, Real.rpow_neg (by positivity), Real.mul_rpow (by positivity) ht.le,
    mul_inv_rev]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The logarithmic normalization and the geometric quadratic potential match exactly. -/
theorem heatKernel_eq_exp_potential {t : ℝ} (ht : 0 < t) (x : V) :
    heatKernel t x = Real.exp
      (-((Module.finrank ℝ V : ℝ) / 2 * Real.log (4 * Real.pi * t)) - ‖x‖ ^ 2 / (4 * t)) := by
  rw [heatKernel_eq_gaussianFormula ht, Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
  congr 1
  ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem heatKernel_potential_scale {t : ℝ} (ht : 0 < t) (x : V) :
    (‖x‖ ^ 2 / (4 * t)) * heatKernel t x =
      ((heatScale t) ^ Module.finrank ℝ V)⁻¹ *
        ((‖(heatScale t)⁻¹ • x‖ ^ 2 / 4) * baseHeat ((heatScale t)⁻¹ • x)) := by
  unfold heatKernel
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]
  have hs : (heatScale t) ^ 2 = t := Real.sq_sqrt ht.le
  rw [hs]
  ring

/-- Integrability of the actual Euclidean heat-kernel entropy potential,
including dimension zero. -/
theorem heatKernel_potential_integrable {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : V => (‖x‖ ^ 2 / (4 * t)) * heatKernel t x) := by
  simp_rw [heatKernel_potential_scale ht]
  exact ((baseHeat_potential_integrable (V := V)).comp_smul
    (inv_ne_zero (heatScale_pos ht).ne')).const_mul _

/-- The potential mean is n/2 at every positive time for the canonical Euclidean kernel. -/
theorem integral_heatKernel_potential {t : ℝ} (ht : 0 < t) :
    (∫ x : V, (‖x‖ ^ 2 / (4 * t)) * heatKernel t x) =
      (Module.finrank ℝ V : ℝ) / 2 := by
  simp_rw [heatKernel_potential_scale ht]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg
    (volume : Measure V) (fun x : V => (‖x‖ ^ 2 / 4) * baseHeat x) (heatScale_pos ht).le,
    integral_baseHeat_potential]
  simp only [smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (heatScale_pos ht).ne'), one_mul]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Continuity of the canonical Euclidean kernel at fixed positive time. -/
theorem continuous_heatKernel (t : ℝ) : Continuous (heatKernel t : V → ℝ) := by
  unfold heatKernel baseHeat
  fun_prop

/-- Integrability includes the zero-dimensional Euclidean space. -/
theorem heatKernel_integrable_all_dimensions {t : ℝ} (ht : 0 < t) :
    Integrable (heatKernel t : V → ℝ) := by
  by_cases hV : Nontrivial V
  · let := hV
    exact heatKernel_int ht
  · have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hV
    exact (continuous_heatKernel t).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
end DifferentialGeometry.Analysis.Parabolic.Euclidean
