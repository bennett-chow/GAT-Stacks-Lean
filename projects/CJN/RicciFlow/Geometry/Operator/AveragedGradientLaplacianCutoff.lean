/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs
import DifferentialGeometry.Geometry.Operator.LaplacianLinearity
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import Mathlib.Topology.Algebra.Support
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-!
# Simultaneous gradient and Laplacian control of cutoff averages

Disjoint derivative supports give bounds independent of the number of summands
before division by the averaging factor.
-/


noncomputable section
namespace DifferentialGeometry.Geometry.Operator
open Bundle _root_.Manifold Set Filter
open DifferentialGeometry.Geometry.Connection
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Averaging cutoffs with disjoint derivative supports divides the gradient-square
bound by the square of the number of summands and the Laplacian bound by that number. -/
theorem exists_average_gradient_laplacian_cutoff
    (g : SmoothRiemannianMetric I M) (f : ℕ → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f i)) (hfc : ∀ i, HasCompactSupport (f i))
    (hfr : ∀ i x, f i x ∈ Icc (0 : ℝ) 1) (o : M) (hfo : ∀ i, f i o = 1)
    {C : ℝ} (hC : 0 ≤ C)
    (hfg : ∀ i x, normGradSqFun g (f i) x ≤ C)
    (hdisjg : ∀ i j x, gradientFun g (f i) x ≠ 0 →
      gradientFun g (f j) x ≠ 0 → i = j)
    (hfl : ∀ i x, |laplacian (LeviCivita g) g (f i) x| ≤ C)
    (hdisj : ∀ i j x, laplacian (LeviCivita g) g (f i) x ≠ 0 →
      laplacian (LeviCivita g) g (f j) x ≠ 0 → i = j) (N : ℕ) :
    ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ χ o = 1 ∧
      (∀ x, normGradSqFun g χ x ≤ C / ((N : ℝ) + 1) ^ 2) ∧
      ∀ x, |laplacian (LeviCivita g) g χ x| ≤ C / ((N : ℝ) + 1) := by
  classical
  let s := Finset.range (N + 1)
  let S : M → ℝ := fun x => ∑ i ∈ s, f i x
  have hS : ContMDiff I 𝓘(ℝ, ℝ) ∞ S := contMDiff_finsetSum fun i _ => hf i
  have hSc : HasCompactSupport S := by
    change HasCompactSupport (fun x => ∑ i ∈ s, f i x)
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      change HasCompactSupport (0 : M → ℝ)
      exact HasCompactSupport.zero
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      change HasCompactSupport (f i + fun x => ∑ j ∈ s, f j x)
      exact (hfc i).add ih
  have hcard : (s.card : ℝ) = (N : ℝ) + 1 := by
    simp only [s, Finset.card_range, Nat.cast_add, Nat.cast_one]
  have hN : 0 < (N : ℝ) + 1 := by positivity
  let χ : M → ℝ := ((N : ℝ) + 1)⁻¹ • S
  have hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ :=
    (contMDiff_const : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun _ : M => ((N : ℝ) + 1)⁻¹)).mul hS
  refine ⟨χ, hχ, hSc.comp_left
    (g := fun r : ℝ => ((N : ℝ) + 1)⁻¹ * r) (mul_zero _), ?_, ?_, ?_, ?_⟩
  · intro x
    have h0 : 0 ≤ S x := Finset.sum_nonneg fun i _ => (hfr i x).1
    have h1 : S x ≤ (N : ℝ) + 1 := by
      calc
        _ ≤ ∑ i ∈ s, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hfr i x).2
        _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    change ((N : ℝ) + 1)⁻¹ * S x ∈ Icc (0 : ℝ) 1
    refine ⟨mul_nonneg (inv_nonneg.mpr hN.le) h0, ?_⟩
    calc
      _ ≤ ((N : ℝ) + 1)⁻¹ * ((N : ℝ) + 1) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hN.le)
      _ = 1 := inv_mul_cancel₀ hN.ne'
  · change ((N : ℝ) + 1)⁻¹ * (∑ i ∈ s, f i o) = 1
    simp only [hfo, Finset.sum_const, nsmul_eq_mul, mul_one, hcard, inv_mul_cancel₀ hN.ne']
  · intro x
    have hsum : gradientFun g S x = ∑ i ∈ s, gradientFun g (f i) x := by
      rw [show S = ∑ i ∈ s, f i from by ext y; simp [S]]
      exact gradientFun_sum g s (fun i _ => (hf i).mdifferentiable (by simp) x)
    have hbound : normGradSqFun g S x ≤ C := by
      change g.inner x (gradientFun g S x) (gradientFun g S x) ≤ C
      rw [hsum]
      by_cases hex : ∃ i ∈ s, gradientFun g (f i) x ≠ 0
      · obtain ⟨i, hi, hni⟩ := hex
        rw [Finset.sum_eq_single i]
        · exact hfg i x
        · intro j _hj hji
          by_contra hnj
          exact hji (hdisjg j i x hnj hni)
        · exact fun hn => (hn hi).elim
      · have hz : ∀ i ∈ s, gradientFun g (f i) x = 0 := by
          intro i hi
          by_contra hn
          exact hex ⟨i, hi, hn⟩
        simpa only [Finset.sum_eq_zero hz, map_zero, zero_apply] using hC
    change g.inner x (gradientFun g χ x) (gradientFun g χ x) ≤ _
    rw [show χ = ((N : ℝ) + 1)⁻¹ • S from rfl,
      gradientFun_const_smul g _ (hS.mdifferentiable (by simp) x)]
    simp only [map_smul, smul_apply, smul_eq_mul]
    have hh := mul_le_mul_of_nonneg_left hbound (sq_nonneg (((N : ℝ) + 1)⁻¹))
    change ((N : ℝ) + 1)⁻¹ ^ 2 *
      g.inner x (gradientFun g S x) (gradientFun g S x) ≤ _ at hh
    convert hh using 1
    · ring
    · simp only [div_eq_mul_inv, inv_pow]; ring
  · intro x
    have hsum : laplacian (LeviCivita g) g S x =
        ∑ i ∈ s, laplacian (LeviCivita g) g (f i) x := by
      exact laplacian_finset_sum_at (LeviCivita g) g s
        (fun i _ => Eventually.of_forall ((hf i).mdifferentiable (by simp)))
        (fun i _ => (gradientFun_contMDiffAt g (hf i).contMDiffAt).mdifferentiableAt (by simp))
    have hsumBound : |laplacian (LeviCivita g) g S x| ≤ C := by
      rw [hsum]
      by_cases hex : ∃ i ∈ s, laplacian (LeviCivita g) g (f i) x ≠ 0
      · obtain ⟨i, hi, hni⟩ := hex
        rw [Finset.sum_eq_single i]
        · exact hfl i x
        · intro j _hj hji
          by_contra hnj
          exact hji (hdisj j i x hnj hni)
        · exact fun hn => (hn hi).elim
      · have hz : ∀ i ∈ s, laplacian (LeviCivita g) g (f i) x = 0 := by
          intro i hi
          by_contra hn
          exact hex ⟨i, hi, hn⟩
        rw [Finset.sum_eq_zero hz, abs_zero]
        exact hC
    rw [show χ = ((N : ℝ) + 1)⁻¹ • S from rfl,
      laplacian_const_smul (LeviCivita g) g _ (hS.mdifferentiable (by simp))
        ((gradientFun_contMDiffAt g hS.contMDiffAt).mdifferentiableAt (by simp)), abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hN.le)]
    calc
      _ ≤ ((N : ℝ) + 1)⁻¹ * C := mul_le_mul_of_nonneg_left hsumBound (inv_nonneg.mpr hN.le)
      _ = C / ((N : ℝ) + 1) := by ring
end DifferentialGeometry.Geometry.Operator
