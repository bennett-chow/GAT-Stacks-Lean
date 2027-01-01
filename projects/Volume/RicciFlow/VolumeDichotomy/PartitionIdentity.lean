/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.Analysis
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Differentiating the Gaussian partition function

Equation (partition) of `VolumeDichotomy02.tex` in its Gaussian-transpose
formulation. The geometric identification of this transpose with the
distributional pairing of the soliton operator is a separate step.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace RicciFlow.VolumeDichotomy

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f S F : X → ℝ}

/-- At every interior temperature above 1, differentiation of the partition
function costs a single potential moment. The moment at twice the temperature
provides an integrable majorant on a neighborhood. -/
theorem hasDerivAt_partitionFunction {T₀ T : ℝ} (hT : max 1 T₀ < T)
    (hf : ∀ x, 0 ≤ f x)
    (hZ : ∀ u, T₀ ≤ u → Integrable (fun x => F x * gaussianWeight f u x) μ)
    (hJ : ∀ u, T₀ ≤ u → Integrable (fun x => f x * F x * gaussianWeight f u x) μ) :
    HasDerivAt (partitionFunction μ f F)
      ((T ^ 2)⁻¹ * ∫ x, f x * F x * gaussianWeight f T x ∂μ) T := by
  have h1 : 1 < T := (le_max_left _ _).trans_lt hT
  have h₀ : T₀ < T := (le_max_right _ _).trans_lt hT
  let D (u : ℝ) (x : X) := (u ^ 2)⁻¹ * (f x * F x * gaussianWeight f u x)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun u x => F x * gaussianWeight f u x) (F' := D)
    (bound := fun x => ‖f x * F x * gaussianWeight f (2 * T) x‖)
    (Ioo_mem_nhds h1 (show T < 2 * T by linarith))
    ((eventually_gt_nhds h₀).mono fun u hu => (hZ u hu.le).aestronglyMeasurable)
    (hZ T h₀.le) ((hJ T h₀.le).const_mul _).aestronglyMeasurable
    (ae_of_all μ fun x u hu => by
      have hu1 : 1 < u := hu.1
      have hu0 : 0 < u := by linarith
      have hInv : (u ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      have hg : gaussianWeight f u x ≤ gaussianWeight f (2 * T) x := by
        apply Real.exp_le_exp.mpr
        simpa only [neg_div] using neg_le_neg (div_le_div_of_nonneg_left (hf x) hu0 hu.2.le)
      have hgpos (v : ℝ) : 0 < gaussianWeight f v x := Real.exp_pos _
      simp only [D, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg u)),
        abs_of_pos (hgpos u), abs_of_pos (hgpos (2 * T))]
      calc
        _ ≤ 1 * (|f x| * |F x| * gaussianWeight f u x) :=
          mul_le_mul_of_nonneg_right hInv
            (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hgpos u).le)
        _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hg (by positivity))
    (hJ (2 * T) (by linarith)).norm
    (ae_of_all μ fun x u hu => by
      have hu0 : u ≠ 0 := ne_of_gt (lt_trans zero_lt_one hu.1)
      have hd := (((hasDerivAt_const u (-f x)).div (hasDerivAt_id u) hu0).exp).const_mul (F x)
      convert hd using 1 <;> simp [D, gaussianWeight, div_eq_mul_inv]
      ring)
  simpa only [partitionFunction, D, integral_const_mul] using! h.2

/-- The exact partition ODE for the explicit transpose, from Gaussian
integrability alone on the ray and nonnegativity of the potential. -/
def partitionStage_of_gaussian_moments {T₀ : ℝ} (h₀ : 1 ≤ T₀)
    (hf : ∀ x, 0 ≤ f x)
    (hZ : ∀ u, T₀ ≤ u → Integrable (fun x => F x * gaussianWeight f u x) μ)
    (hJ : ∀ u, T₀ ≤ u → Integrable (fun x => f x * F x * gaussianWeight f u x) μ)
    (hS : ∀ u, T₀ ≤ u → Integrable (fun x => S x * F x * gaussianWeight f u x) μ)
    (hQ : ∀ u, T₀ ≤ u → Integrable (fun x => F x * gaussianTranspose f S u x) μ) :
    PartitionStage μ f S F (T₀ + 1) where
  derivative T := (T ^ 2)⁻¹ * ∫ x, f x * F x * gaussianWeight f T x ∂μ
  hasDeriv T hT := hasDerivAt_partitionFunction (by rw [max_eq_right h₀]; linarith) hf hZ hJ
  identity T hT := by
    have hlarge : T₀ ≤ T := by linarith
    have hpos : 0 < T := by linarith
    let G := gaussianWeight f T
    let R (x : X) := (((2 * S x - 1) * T⁻¹ - T⁻¹ ^ 2 * S x) * F x) * G x
    have hR : Integrable R μ := by
      refine (((hS T hlarge).const_mul (2 * T⁻¹ - T⁻¹ ^ 2)).sub
        ((hZ T hlarge).const_mul T⁻¹)).congr ?_
      exact ae_of_all μ fun x => by dsimp [R, G]; ring
    unfold partitionFunction transposePairing
    change _ = _ + ∫ x, R x ∂μ
    rw [← integral_add (hQ T hlarge) hR]
    have hc : T * (T ^ 2)⁻¹ = T⁻¹ := by field_simp
    rw [← mul_assoc, hc, ← integral_const_mul, ← integral_sub
      ((hJ T hlarge).const_mul _) (hZ T hlarge), ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all μ fun x => by dsimp [R, G, gaussianTranspose]; ring

end RicciFlow.VolumeDichotomy
