/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PositiveSourceIshiiEuclidean
import DifferentialGeometry.Analysis.Viscosity.Parabolic

/-! # The adjoint pairing for regularized Euclidean subsolutions -/

noncomputable section
open Set MeasureTheory DifferentialGeometry.Analysis.Viscosity
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure
open scoped ContDiff Matrix.Norms.Elementwise

namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

private abbrev Idx (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := Fin (Module.finrank ℝ E)

private theorem integrable_mul_test_deriv
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {μ : Measure F} [IsLocallyFiniteMeasure μ] {Ω : Set F} (hΩ : IsOpen Ω)
    {u : F → ℝ} (hu : ContinuousOn u Ω) {ψ : F → ℝ} (hc : Continuous ψ)
    (hcomp : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ω) :
    Integrable (fun x => u x * ψ x) μ :=
  ((hu.mul hc.continuousOn).continuous_of_tsupport_subset hΩ
    (tsupport_mul_subset_right.trans hs)).integrable_of_hasCompactSupport hcomp.mul_left

/-- This estimate is used on the regularized functions and their strictly
positive regularized spatial matrices before passing to the limit. -/
theorem ishii_integral_le_of_regularized_upper_tests
    {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    {A : ℝ × E → Matrix (Idx E) (Idx E) ℝ} {β : ℝ × E → Idx E → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 2 (fun p => A p i j) Ω)
    (hp : ∀ p ∈ Ω, (A p).PosDef) (hβ : ∀ i, ContDiffOn ℝ 1 (fun p => β p i) Ω)
    {u r : ℝ × E → ℝ} (hu : LocallyLipschitzOn Ω u) (hr : LocallyLipschitzOn Ω r)
    (htest : ∀ p ∈ Ω, ∀ ψ : ℝ × E → ℝ, ContDiff ℝ ∞ ψ →
      IsLocalMax (fun q => u q - ψ q) p → positiveSourceIshiiEuclideanOperator A β ψ p ≤ r p)
    {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) (h0 : ∀ p, 0 ≤ φ p) :
    (∫ p, u p * positiveSourceIshiiEuclideanAdjoint A β φ p - r p * φ p
      ∂((volume : Measure ℝ).prod (modelHaar (E := E)))) ≤ 0 := by
  classical
  let μ := (volume : Measure ℝ).prod (modelHaar (E := E))
  let e := chartModelBasis E
  let d (i : Idx E) : ℝ × E := (0, e i)
  let b (p : ℝ × E) := e.equivFunL.symm (β p)
  have hb : ContDiffOn ℝ 1 b Ω :=
    e.equivFunL.symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hβ)
  have hcoord (p : ℝ × E) (i : Idx E) : e.repr (b p) i = β p i :=
    congrFun (e.equivFunL.apply_symm_apply (β p)) i
  have hdir (p : ℝ × E) : (1, b p) = (1, 0) + ∑ i, β p i • d i := by
    have hbasis : b p = ∑ k, β p k • e k := e.equivFun_symm_apply _
    rw [hbasis]
    apply Prod.ext <;> simp [d, Prod.fst_sum, Prod.snd_sum]
  have hineq := parabolic_distribution_le_of_upper_tests_of_locallyLipschitzOn
    (μ := μ) e hΩ hu (contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (hA i)) hp hb
    (c := fun _ => 0) (LipschitzWith.const (0 : ℝ)).locallyLipschitz.locallyLipschitzOn hr
    (fun p h ψ hψ hm => by
      rw [hdir, map_add, map_sum]
      simp only [map_smul, smul_eq_mul, zero_mul, add_zero]
      have H := htest p h ψ hψ hm
      unfold positiveSourceIshiiEuclideanOperator at H
      dsimp only [e, d]
      linarith only [H]) hφ hc hs h0
  simp only [hcoord, zero_mul, zero_sub, neg_mul, integral_neg] at hineq
  let a i j := fun p => A p i j * φ p
  let g i := fun p => β p i * φ p
  let P i j := fun p => fderiv ℝ (fderiv ℝ (a i j)) p (d j) (d i)
  let Q i := fun p => fderiv ℝ (g i) p (d i)
  let T := fun (p : ℝ × E) => fderiv ℝ φ p (1, 0)
  have hP (i j) : Integrable (fun p => u p * P i j p) μ := by
    have ha : ContDiff ℝ 2 (a i j) := ((hA i j).mul hφ.contDiffOn).contDiff_of_tsupport_subset
      hΩ (tsupport_mul_subset_right.trans hs)
    have hac : HasCompactSupport (a i j) := hc.mul_left
    apply integrable_mul_test_deriv hΩ hu.continuousOn
    · exact (((ha.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).clm_apply
        continuous_const).clm_apply continuous_const
    · exact ((hac.fderiv ℝ).fderiv_apply ℝ (d j)).comp_left
        (g := fun L : (ℝ × E) →L[ℝ] ℝ => L (d i)) rfl
    · exact (tsupport_comp_subset (g := fun L : (ℝ × E) →L[ℝ] ℝ => L (d i)) rfl _).trans
        ((tsupport_fderiv_apply_subset ℝ (d j)).trans ((tsupport_fderiv_subset ℝ).trans
          (tsupport_mul_subset_right.trans hs)))
  have hQ (i) : Integrable (fun p => u p * Q i p) μ := by
    have hg : ContDiff ℝ 1 (g i) := ((hβ i).mul (hφ.of_le (by norm_num)).contDiffOn
      ).contDiff_of_tsupport_subset hΩ (tsupport_mul_subset_right.trans hs)
    have hgc : HasCompactSupport (g i) := hc.mul_left
    exact integrable_mul_test_deriv hΩ hu.continuousOn
      ((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const) (hgc.fderiv_apply ℝ _)
      ((tsupport_fderiv_apply_subset ℝ _).trans (tsupport_mul_subset_right.trans hs))
  have hT : Integrable (fun p => u p * T p) μ := integrable_mul_test_deriv hΩ hu.continuousOn
    ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const) (hc.fderiv_apply ℝ _)
    ((tsupport_fderiv_apply_subset ℝ _).trans hs)
  have hR : Integrable (fun p => r p * φ p) μ :=
    integrable_mul_test_deriv hΩ hr.continuousOn hφ.continuous hc hs
  have hPs i := integrable_finsetSum Finset.univ (fun j _ => hP i j)
  have hPsum := integrable_finsetSum Finset.univ (fun i _ => hPs i)
  have hQsum := integrable_finsetSum Finset.univ (fun i _ => hQ i)
  change (∫ p, u p * (-(∑ i, ∑ j, P i j p) - (∑ i, Q i p) - T p) - r p * φ p ∂μ) ≤ 0
  simp only [mul_sub, mul_neg, Finset.mul_sum]
  have h1 := integral_sub ((hPsum.neg.sub hQsum).sub hT) hR
  have h2 := integral_sub (hPsum.neg.sub hQsum) hT
  have h3 := integral_sub hPsum.neg hQsum
  simp only [Pi.sub_apply, Pi.neg_apply] at h1 h2 h3
  rw [h1, h2, h3, integral_neg, integral_finsetSum Finset.univ (fun i _ => hPs i),
    integral_finsetSum Finset.univ (fun i _ => hQ i)]
  simp_rw [integral_finsetSum Finset.univ (fun j _ => hP _ j)]
  dsimp only [μ, e] at hineq
  dsimp only [μ, P, Q, T, a, g, d, e]
  linarith only [hineq]

end RicciFlow.VolumeDichotomy
