/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Finite sampled energy costs from actual local mean oscillation. -/
noncomputable section
open Set MeasureTheory Function Filter
open scoped BigOperators
namespace MeasureTheory

/-- Disjoint inner regions and mean oscillation on larger regions control the
actual finite sampled energy cost. The outer-to-inner mass factor is explicit. -/
theorem sum_sampled_energy_le_integral
    {X ι : Type*} [MeasurableSpace X] [Fintype ι] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x)
    (B D : ι → Set X) (hB : ∀ j, MeasurableSet (B j))
    (hdis : Pairwise (Disjoint on B)) (hsub : ∀ j, B j ⊆ D j)
    (k c : ι → ℝ) {ψ L e : ℝ} (hψ : 0 ≤ ψ) (hL : 0 ≤ L) (he : 0 ≤ e)
    (hmean : ∀ j, (⨍ x in D j, |f x - k j| ∂μ) ≤ ψ)
    (hvolume : ∀ j, μ.real (D j) ≤ L * μ.real (B j))
    (hcost : ∀ j, c j ≤ k j + e) :
    (∑ j, c j * μ.real (B j)) ≤ ∫ x, f x ∂μ + (ψ * L + e) * μ.real univ := by
  classical
  have hlocal (j : ι) : c j * μ.real (B j) ≤
      ∫ x in B j, f x ∂μ + (ψ * L + e) * μ.real (B j) := by
    have habs : Integrable (fun x => |f x - k j|) μ := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hf.sub (integrable_const (k j))).norm
    have hp (x : X) : k j ≤ f x + |f x - k j| := by
      have hh := neg_le_abs (f x - k j)
      linarith
    have hi := integral_mono (μ := μ.restrict (B j)) (integrable_const (k j))
      (hf.integrableOn.add habs.integrableOn) hp
    dsimp only [Pi.add_apply] at hi
    rw [integral_const, integral_add hf.integrableOn habs.integrableOn,
      measureReal_restrict_apply_univ, smul_eq_mul] at hi
    have hiD := setIntegral_mono_set habs.integrableOn
      (Eventually.of_forall fun x => abs_nonneg (f x - k j)) (hsub j).eventuallySubset
    have havg : (∫ x in D j, |f x - k j| ∂μ) =
        μ.real (D j) * (⨍ x in D j, |f x - k j| ∂μ) := by
      simpa only [measureReal_restrict_apply_univ, smul_eq_mul] using
        (measure_smul_average (μ.restrict (D j)) (fun x => |f x - k j|)).symm
    have hbound : (∫ x in D j, |f x - k j| ∂μ) ≤ ψ * L * μ.real (B j) := by
      rw [havg]
      have h₁ := mul_le_mul_of_nonneg_left (hmean j) (measureReal_nonneg : 0 ≤ μ.real (D j))
      have h₂ := mul_le_mul_of_nonneg_left (hvolume j) hψ
      nlinarith
    have hc := mul_le_mul_of_nonneg_right (hcost j) (measureReal_nonneg : 0 ≤ μ.real (B j))
    nlinarith
  have hh := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset ι)) => hlocal j)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    ← integral_iUnion_fintype hB hdis (fun _ => hf.integrableOn),
    ← measureReal_iUnion_fintype hdis hB] at hh
  have hi : (∫ x in ⋃ j, B j, f x ∂μ) ≤ ∫ x, f x ∂μ := by
    simpa only [setIntegral_univ] using setIntegral_mono_set hf.integrableOn
      (Eventually.of_forall hf0) (subset_univ (⋃ j, B j)).eventuallySubset
  have hm := mul_le_mul_of_nonneg_left
    (measureReal_mono (μ := μ) (subset_univ (⋃ j, B j)) (measure_ne_top μ _))
    (add_nonneg (mul_nonneg hψ hL) he)
  exact hh.trans (add_le_add hi hm)
end MeasureTheory
