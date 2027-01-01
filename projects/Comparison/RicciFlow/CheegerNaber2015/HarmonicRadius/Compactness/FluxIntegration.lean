/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.Flux
import DifferentialGeometry.Analysis.Calculus.ContDiff.Support
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Euclidean integration by parts for the coordinate flux on compact parameter domains -/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace DifferentialGeometry.HarmonicRadius
open Tensor.Coordinates

variable {n : ℕ}

theorem partialDeriv_sub {x : Coordinates n} {f g : Coordinates n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : ModelIndex n) :
    partialDeriv i (fun y => f y - g y) x = partialDeriv i f x - partialDeriv i g x := by
  simp only [partialDeriv, fderiv_fun_sub hf hg, sub_apply]

theorem coordinateDiv_cutoff_product {x : Coordinates n} {χ w : Coordinates n → ℝ}
    {Y : ModelIndex n → Coordinates n → ℝ} (hχ : DifferentiableAt ℝ χ x)
    (hw : DifferentiableAt ℝ w x) (hY : ∀ i, DifferentiableAt ℝ (Y i) x) :
    coordinateDiv (fun i y => χ y * w y * Y i y) x =
      χ x * (∑ i, partialDeriv i w x * Y i x) +
      w x * (χ x * coordinateDiv Y x + ∑ i, partialDeriv i χ x * Y i x) := by
  unfold coordinateDiv
  simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [partialDeriv_mul (f := fun y => χ y * w y) (hχ.mul hw) (hY i), partialDeriv_mul hχ hw]
  ring

theorem integral_partialDeriv_eq_zero {F : Coordinates n → ℝ}
    (hF : ContDiff ℝ ∞ F) (hK : HasCompactSupport F) (i : ModelIndex n) :
    ∫ x, partialDeriv i F x = 0 := by
  have hDF : Integrable (fun x => fderiv ℝ F x (modelBasis n i)) :=
    ((hF.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hK.fderiv_apply _ _)
  have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (Coordinates n))) (f := fun _ => (1 : ℝ)) (g := F)
    (v := modelBasis n i) (by simp)
    (by simpa using hDF) (by simpa using hF.continuous.integrable_of_hasCompactSupport hK)
    (fun _ _ => differentiableAt_const _) (fun _ _ => hF.differentiable (by simp) _)
  simpa [partialDeriv] using hh

theorem setIntegral_coordinateDiv_cutoff_product {U K : Set (Coordinates n)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {χ w : Coordinates n → ℝ}
    {Y : ModelIndex n → Coordinates n → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (hw : ContDiffOn ℝ ∞ w U) (hY : ∀ i, ContDiffOn ℝ ∞ (Y i) U) :
    ∫ x in K, coordinateDiv (fun i y => χ y * w y * Y i y) x = 0 := by
  let F (i : ModelIndex n) (x : Coordinates n) := χ x * w x * Y i x
  have hS (i) : tsupport (F i) ⊆ K := by
    apply (tsupport_mul_subset_left (f := fun x => χ x * w x) (g := Y i)).trans
    exact tsupport_mul_subset_left.trans hχK
  have hF (i) : ContDiff ℝ ∞ (F i) :=
    ((hχ.contDiffOn.mul hw).mul (hY i)).contDiff_of_tsupport_subset hU ((hS i).trans hKU)
  have hFC (i) : HasCompactSupport (F i) := hK.of_isClosed_subset (isClosed_tsupport _) (hS i)
  have hDF (i) : Integrable (partialDeriv i (F i)) :=
    (((hF i).continuous_fderiv (by simp)).clm_apply continuous_const)
      |>.integrable_of_hasCompactSupport ((hFC i).fderiv_apply _ _)
  change (∫ x in K, ∑ i, partialDeriv i (F i) x) = 0
  rw [integral_finsetSum _ (fun i _ => (hDF i).integrableOn)]
  apply Finset.sum_eq_zero
  intro i _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_partialDeriv_eq_zero (hF i) (hFC i) i
  · intro x hx
    apply image_eq_zero_of_notMem_tsupport
    exact fun hh => hx (hS i (tsupport_fderiv_apply_subset ℝ _ hh))

end DifferentialGeometry.HarmonicRadius
