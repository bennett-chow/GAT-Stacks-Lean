/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.CoordinateMoments
import Mathlib.Analysis.MeanInequalities

/-! # Finite coordinate moment comparison for a tensor norm -/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace DifferentialGeometry.PoissonHessian

def finiteMomentBound (N : ℕ) (P J C q : ℝ) :=
  P ^ q * (2 : ℝ) ^ q * ((N : ℝ) ^ (q-1) * (N*C) + J ^ q)

/-- The integral of a norm bounded by a finite sum of coordinate magnitudes and a drift is
controlled by their individual moments. Input functions are measurable only on the tested set. -/
theorem lintegral_rpow_of_finite_sum {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (S : Set X) (f : X → ℝ) (e : ι → X → ℝ) {P J C q : ℝ}
    (hP : 0 ≤ P) (hJ : 0 ≤ J) (hC : 0 ≤ C) (hq : 1 ≤ q)
    (h₀ : 0 ≤ᵐ[μ.restrict S] f) (he : ∀ i, AEMeasurable (e i) (μ.restrict S))
    (h : ∀ᵐ x ∂μ.restrict S, f x ≤ P * ((∑ i, |e i x|) + J))
    (hI : ∀ i, (∫⁻ x in S, ENNReal.ofReal (|e i x| ^ q) ∂μ) ≤ ENNReal.ofReal C * μ S) :
    (∫⁻ x in S, ENNReal.ofReal (f x ^ q) ∂μ) ≤
      ENNReal.ofReal (finiteMomentBound (Fintype.card ι) P J C q) * μ S := by
  classical
  let N := Fintype.card ι
  let A := P^q * (2:ℝ)^q
  let B := (N : ℝ)^(q-1)
  have hq₀ : 0 ≤ q := zero_le_one.trans hq
  have hA : 0 ≤ A := mul_nonneg (Real.rpow_nonneg hP _) (Real.rpow_nonneg (by norm_num) _)
  have hB : 0 ≤ B := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hJq : 0 ≤ J^q := Real.rpow_nonneg hJ _
  have heq (i : ι) (x : X) : 0 ≤ |e i x|^q := Real.rpow_nonneg (abs_nonneg _) _
  have H := lintegral_mono_ae (μ := μ.restrict S) (f := fun x => ENNReal.ofReal (f x ^ q))
    (g := fun x => ENNReal.ofReal (A * (B*(∑ i, |e i x| ^ q) + J^q))) (by
      filter_upwards [h,h₀] with x hx hx₀
      apply ENNReal.ofReal_le_ofReal
      have hsum := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
        (f := fun i => |e i x|) Finset.univ hq
        (fun _ _ => abs_nonneg _)
      apply (Real.rpow_le_rpow hx₀ hx hq₀).trans
      dsimp only [A]
      rw [Real.mul_rpow hP (add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hJ),mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hP _)
      apply (rpow_add_le_pow_two_mul (Finset.sum_nonneg fun _ _ => abs_nonneg _) hJ hq₀).trans
      exact mul_le_mul_of_nonneg_left (add_le_add hsum le_rfl) (Real.rpow_nonneg (by norm_num) _))
  have hfinite : (∫⁻ x in S, ∑ i, ENNReal.ofReal (|e i x| ^ q) ∂μ) ≤
      ENNReal.ofReal (N*C) * μ S := by
    rw [lintegral_finsetSum' _ (fun i _ => ((he i).abs.pow_const q).ennreal_ofReal)]
    apply (Finset.sum_le_sum fun i _ => hI i).trans_eq
    rw [← Finset.sum_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    simp only [ENNReal.ofReal_natCast,N]
  apply H.trans
  simp_rw [ENNReal.ofReal_mul hA,
    ENNReal.ofReal_add (mul_nonneg hB (Finset.sum_nonneg fun i _ => heq i _)) hJq,
    ENNReal.ofReal_mul hB,ENNReal.ofReal_sum_of_nonneg (fun i _ => heq i _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_right _ measurable_const,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,setLIntegral_const]
  change _ ≤ ENNReal.ofReal (A*(B*(N*C)+J^q)) * μ S
  rw [ENNReal.ofReal_mul hA,
    ENNReal.ofReal_add (mul_nonneg hB (mul_nonneg (Nat.cast_nonneg _) hC)) hJq,
    ENNReal.ofReal_mul hB,mul_assoc,add_mul,mul_assoc]
  exact mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hfinite) le_rfl)

end DifferentialGeometry.PoissonHessian
