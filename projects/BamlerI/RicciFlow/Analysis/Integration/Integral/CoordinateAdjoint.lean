/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Integral.CompactSupport
import DifferentialGeometry.Analysis.Calculus.ContDiff.Support
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Distributional pairings for a compact parabolic test

The formal adjoint of a nondivergence parabolic operator is integrable against a
locally integrable scalar when applied to a compact C2 test. Its integral equals
the separate distributional pairings, with all summation and subtraction justified.

No derivative of the weak scalar, Haar assumption on the measure, positivity or
symmetry of the principal coefficients, or ellipticity is needed. The two finite
index types and their constant differentiation directions may differ.
-/

set_option autoImplicit false
noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology
namespace RicciFlow.Analysis

/-- The compact-test formal adjoint is integrable against a locally integrable
function, and its integral is the usual sum of distributional pairings. -/
theorem integral_parabolic_adjoint_of_compact_test
    {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}
    [Fintype ι] [Fintype κ] {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : LocallyIntegrableOn u Ω μ)
    {A : ι → κ → E → ℝ} {b : κ → E → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 2 (A i j) Ω)
    (hb : ∀ j, ContDiffOn ℝ 1 (b j) Ω)
    (v : ι → E) (w : κ → E) (e : E) (c : ℝ)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ω) :
    let Q := fun x => -(∑ i, ∑ j, fderiv ℝ (fderiv ℝ (fun y => A i j y * φ y))
      x (w j) (v i)) - (∑ j, fderiv ℝ (fun y => b j y * φ y) x (w j)) -
        fderiv ℝ φ x e - c * φ x;
    Integrable (fun x => u x * Q x) μ ∧
      (∫ x, u x * Q x ∂μ) =
        -(∑ i, ∑ j, ∫ x, u x * fderiv ℝ (fderiv ℝ (fun y => A i j y * φ y))
          x (w j) (v i) ∂μ) -
        (∑ j, ∫ x, u x * fderiv ℝ (fun y => b j y * φ y) x (w j) ∂μ) -
        (∫ x, u x * fderiv ℝ φ x e ∂μ) - (∫ x, c * u x * φ x ∂μ) := by
  classical
  intro Q
  have hF (i : ι) (j : κ) : ContDiff ℝ 2 (fun y => A i j y * φ y) :=
    ((hA i j).mul hφ.contDiffOn).contDiff_of_tsupport_subset hΩ
      (tsupport_mul_subset_right.trans hφs)
  have hB (j : κ) : ContDiff ℝ 1 (fun y => b j y * φ y) :=
    ((hb j).mul (hφ.of_le (by norm_num)).contDiffOn).contDiff_of_tsupport_subset hΩ
      (tsupport_mul_subset_right.trans hφs)
  have hsecond (i : ι) (j : κ) : Integrable
      (fun x => u x * fderiv ℝ (fderiv ℝ (fun y => A i j y * φ y)) x (w j) (v i)) μ := by
    have hs : tsupport (fun x => fderiv ℝ (fderiv ℝ (fun y => A i j y * φ y))
        x (w j) (v i)) ⊆ tsupport φ :=
      (tsupport_comp_subset (g := fun L : E →L[ℝ] ℝ => L (v i)) rfl _).trans
        ((tsupport_fderiv_apply_subset ℝ (w j)).trans
          ((tsupport_fderiv_subset ℝ).trans tsupport_mul_subset_right))
    exact hu.integrable_smul_right_of_hasCompactSupport
      (((((hF i j).fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).clm_apply continuous_const)
      (hφc.of_isClosed_subset (isClosed_tsupport _) hs) (hs.trans hφs)
  have hfirst (j : κ) : Integrable
      (fun x => u x * fderiv ℝ (fun y => b j y * φ y) x (w j)) μ :=
    hu.integrable_smul_right_of_hasCompactSupport
      (((hB j).continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (hφc.mul_left.fderiv_apply ℝ (w j))
      ((tsupport_fderiv_apply_subset ℝ (w j)).trans (tsupport_mul_subset_right.trans hφs))
  have htime : Integrable (fun x => u x * fderiv ℝ φ x e) μ :=
    hu.integrable_smul_right_of_hasCompactSupport
      ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const)
      (hφc.fderiv_apply ℝ e) ((tsupport_fderiv_apply_subset ℝ e).trans hφs)
  have hzero : Integrable (fun x => c * u x * φ x) μ := by
    have hi : Integrable (fun x => u x * φ x) μ :=
      hu.integrable_smul_right_of_hasCompactSupport hφ.continuous hφc hφs
    simpa only [mul_assoc] using hi.const_mul c
  let F : E → ℝ := fun x => ∑ i, ∑ j, u x *
    fderiv ℝ (fderiv ℝ (fun y => A i j y * φ y)) x (w j) (v i)
  let B : E → ℝ := fun x => ∑ j, u x * fderiv ℝ (fun y => b j y * φ y) x (w j)
  have hFi : Integrable F μ := integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => hsecond i j
  have hBi : Integrable B μ := integrable_finsetSum _ fun j _ => hfirst j
  have hfun : (fun x => u x * Q x) =
      (fun x => ((-F x - B x) - u x * fderiv ℝ φ x e) - c * u x * φ x) := by
    funext x
    dsimp only [F, B, Q]
    simp only [← Finset.mul_sum]
    ring
  have hFeq : (∫ x, F x ∂μ) = ∑ i, ∑ j, ∫ x, u x *
      fderiv ℝ (fderiv ℝ (fun y => A i j y * φ y)) x (w j) (v i) ∂μ := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hsecond i j))]
    exact Finset.sum_congr rfl (fun i _ => integral_finsetSum _ (fun j _ => hsecond i j))
  have hBeq : (∫ x, B x ∂μ) = ∑ j, ∫ x, u x *
      fderiv ℝ (fun y => b j y * φ y) x (w j) ∂μ :=
    integral_finsetSum _ (fun j _ => hfirst j)
  rw [hfun]
  refine ⟨((hFi.neg.sub hBi).sub htime).sub hzero, ?_⟩
  have h1 := integral_sub ((hFi.neg.sub hBi).sub htime) hzero
  have h2 := integral_sub (hFi.neg.sub hBi) htime
  have h3 := integral_sub hFi.neg hBi
  change (∫ x, -F x - B x - u x * fderiv ℝ φ x e - c * u x * φ x ∂μ) = _ at h1
  change (∫ x, -F x - B x - u x * fderiv ℝ φ x e ∂μ) = _ at h2
  change (∫ x, -F x - B x ∂μ) = _ at h3
  simp only [Pi.sub_apply, Pi.neg_apply] at h1 h2 h3
  rw [h1, h2, h3, integral_neg, hFeq, hBeq]

end RicciFlow.Analysis
