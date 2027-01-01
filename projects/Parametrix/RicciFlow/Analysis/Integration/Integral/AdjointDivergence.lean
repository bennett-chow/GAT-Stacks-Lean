/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.Derivative.AdjointDivergence
import DifferentialGeometry.Analysis.Integration.Integral.CompactSupport
import DifferentialGeometry.Analysis.Calculus.ContDiff.Support
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integrating the adjoint cancellation against a locally integrable function

Only the coefficients and compact test are differentiated. Every term on the
left is integrable because its continuous differentiated test has compact support
inside the domain. The right side is then identified by the pointwise adjoint
identity, also at points outside the domain where all test derivatives vanish.

The measure is arbitrary; no Haar property, finite dimensionality, positivity of
the density, or derivative of the locally integrable function is required.
-/

set_option autoImplicit false
noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology
namespace RicciFlow.Analysis

private theorem tsupport_second_deriv_subset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (v w : E) :
    tsupport (fun x => fderiv ℝ (fderiv ℝ f) x v w) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  by_contra hn
  have hnd : x ∉ tsupport (fderiv ℝ f) := fun h => hn (tsupport_fderiv_subset ℝ h)
  apply hx
  change fderiv ℝ (fderiv ℝ f) x v w = 0
  rw [fderiv_of_notMem_tsupport ℝ hnd]
  rfl

private theorem weighted_adjoint_identity_of_support
    {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [Fintype κ] {Ω : Set E} (hΩ : IsOpen Ω)
    {A : ι → κ → E → ℝ} {b : κ → E → ℝ} {ρ θ : E → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 2 (fun y => A i j y * ρ y) Ω)
    (hρ : ContDiffOn ℝ 1 ρ Ω) (v : ι → E) (w : κ → E) (e : E)
    (hdiv : ∀ x ∈ Ω, ∀ j,
      (∑ i, fderiv ℝ (fun y => A i j y * ρ y) x (v i)) + b j x * ρ x = 0)
    (ht : ∀ x ∈ Ω, fderiv ℝ ρ x e = θ x * ρ x)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφs : tsupport φ ⊆ Ω)
    (x : E) :
      -(∑ i, ∑ j, fderiv ℝ (fderiv ℝ (fun y => A i j y * (ρ y * φ y)))
        x (w j) (v i)) -
        (∑ j, fderiv ℝ (fun y => b j y * (ρ y * φ y)) x (w j)) -
        fderiv ℝ (fun y => ρ y * φ y) x e =
          -(∑ i, ∑ j, fderiv ℝ (fun y => A i j y * ρ y * fderiv ℝ φ y (v i)) x (w j)) -
            ρ x * fderiv ℝ φ x e - θ x * ρ x * φ x := by
  by_cases hx : x ∈ Ω
  · exact weighted_parabolic_adjoint_eq_divergence hΩ hA v w e hdiv hφ.contDiffOn hx
      ((hρ.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero) (ht x hx)
  · have hxφ : x ∉ tsupport φ := fun h => hx (hφs h)
    have hz : φ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hxφ
    have hsz (i : ι) (j : κ) :
        fderiv ℝ (fderiv ℝ (fun y => A i j y * (ρ y * φ y))) x = 0 := by
      have hh : (fun y => A i j y * (ρ y * φ y)) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [hz] with y hy
        simp only [hy, mul_zero]
      rw [hh.fderiv.fderiv_eq]
      simp
    have hbz (j : κ) : fderiv ℝ (fun y => b j y * (ρ y * φ y)) x = 0 := by
      have hh : (fun y => b j y * (ρ y * φ y)) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [hz] with y hy
        simp only [hy, mul_zero]
      rw [hh.fderiv_eq]
      simp
    have htz : fderiv ℝ (fun y => ρ y * φ y) x = 0 := by
      have hh : (fun y => ρ y * φ y) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [hz] with y hy
        simp only [hy, mul_zero]
      rw [hh.fderiv_eq]
      simp
    have hfz (i : ι) (j : κ) :
        fderiv ℝ (fun y => A i j y * ρ y * fderiv ℝ φ y (v i)) x = 0 := by
      have hh : (fun y => A i j y * ρ y * fderiv ℝ φ y (v i)) =ᶠ[𝓝 x]
          (fun _ => (0 : ℝ)) := by
        filter_upwards [hz.fderiv (𝕜 := ℝ)] with y hy
        rw [hy]
        simp
      rw [hh.fderiv_eq]
      simp
    simp only [hsz, hbz, htz, hfz, zero_apply, Finset.sum_const_zero,
      fderiv_of_notMem_tsupport ℝ hxφ, image_eq_zero_of_notMem_tsupport hxφ,
      mul_zero, neg_zero, sub_zero]

/-- The weighted formal adjoint, integrated against a locally integrable
function, equals its divergence expression on the test. The function `u` is
never differentiated. -/
theorem integral_weighted_parabolic_adjoint_eq_divergence
    {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}
    [Fintype ι] [Fintype κ] {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : LocallyIntegrableOn u Ω μ)
    {A : ι → κ → E → ℝ} {b : κ → E → ℝ} {ρ θ : E → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 2 (fun y => A i j y * ρ y) Ω)
    (hρ : ContDiffOn ℝ 1 ρ Ω) (v : ι → E) (w : κ → E) (e : E)
    (hdiv : ∀ x ∈ Ω, ∀ j,
      (∑ i, fderiv ℝ (fun y => A i j y * ρ y) x (v i)) + b j x * ρ x = 0)
    (ht : ∀ x ∈ Ω, fderiv ℝ ρ x e = θ x * ρ x)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ω) :
    -(∑ i, ∑ j, ∫ x, u x * fderiv ℝ (fderiv ℝ (fun y => A i j y * (ρ y * φ y)))
      x (w j) (v i) ∂μ) -
      (∑ j, ∫ x, u x * fderiv ℝ (fun y => b j y * (ρ y * φ y)) x (w j) ∂μ) -
      (∫ x, u x * fderiv ℝ (fun y => ρ y * φ y) x e ∂μ) =
      ∫ x, u x * (-(∑ i, ∑ j, fderiv ℝ
        (fun y => A i j y * ρ y * fderiv ℝ φ y (v i)) x (w j)) -
          ρ x * fderiv ℝ φ x e - θ x * ρ x * φ x) ∂μ := by
  classical
  have hb (j : κ) : ContDiffOn ℝ 1 (fun x => b j x * ρ x) Ω := by
    have hd : ContDiffOn ℝ 1
        (fun x => -(∑ i, fderiv ℝ (fun y => A i j y * ρ y) x (v i))) Ω :=
      (ContDiffOn.sum fun i _ => ((hA i j).fderiv_of_isOpen hΩ (by norm_num)).clm_apply
        contDiffOn_const).neg
    apply hd.congr
    intro x hx
    linear_combination hdiv x hx j
  have hF (i : ι) (j : κ) : ContDiff ℝ 2 (fun y => A i j y * (ρ y * φ y)) := by
    simpa only [mul_assoc] using (((hA i j).mul hφ.contDiffOn).contDiff_of_tsupport_subset hΩ
      (tsupport_mul_subset_right.trans hφs))
  have hB (j : κ) : ContDiff ℝ 1 (fun y => b j y * (ρ y * φ y)) := by
    simpa only [mul_assoc] using (((hb j).mul (hφ.of_le
      (by norm_num)).contDiffOn).contDiff_of_tsupport_subset
      hΩ (tsupport_mul_subset_right.trans hφs))
  have hT : ContDiff ℝ 1 (fun y => ρ y * φ y) :=
    (hρ.mul (hφ.of_le (by norm_num)).contDiffOn).contDiff_of_tsupport_subset hΩ
      (tsupport_mul_subset_right.trans hφs)
  have hsecond (i : ι) (j : κ) : Integrable
      (fun x => u x * fderiv ℝ (fderiv ℝ (fun y => A i j y * (ρ y * φ y)))
        x (w j) (v i)) μ := by
    have hs : tsupport (fun x => fderiv ℝ (fderiv ℝ
        (fun y => A i j y * (ρ y * φ y))) x (w j) (v i)) ⊆ tsupport φ :=
      (tsupport_second_deriv_subset _ (w j) (v i)).trans
        (tsupport_mul_subset_right.trans tsupport_mul_subset_right)
    exact hu.integrable_smul_right_of_hasCompactSupport
      (((((hF i j).fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).clm_apply continuous_const)
      (hφc.of_isClosed_subset (isClosed_tsupport _) hs) (hs.trans hφs)
  have hfirst (j : κ) : Integrable
      (fun x => u x * fderiv ℝ (fun y => b j y * (ρ y * φ y)) x (w j)) μ :=
    hu.integrable_smul_right_of_hasCompactSupport
      (((hB j).continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (hφc.mul_left.mul_left.fderiv_apply ℝ (w j))
      ((tsupport_fderiv_apply_subset ℝ (w j)).trans
        (tsupport_mul_subset_right.trans (tsupport_mul_subset_right.trans hφs)))
  have htime : Integrable (fun x => u x * fderiv ℝ (fun y => ρ y * φ y) x e) μ :=
    hu.integrable_smul_right_of_hasCompactSupport
      ((hT.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (hφc.mul_left.fderiv_apply ℝ e)
      ((tsupport_fderiv_apply_subset ℝ e).trans (tsupport_mul_subset_right.trans hφs))
  have hpoint := weighted_adjoint_identity_of_support hΩ hA hρ v w e hdiv ht hφ hφs
  let F : E → ℝ := fun x => ∑ i, ∑ j, u x *
    fderiv ℝ (fderiv ℝ (fun y => A i j y * (ρ y * φ y))) x (w j) (v i)
  let B : E → ℝ := fun x => ∑ j, u x *
    fderiv ℝ (fun y => b j y * (ρ y * φ y)) x (w j)
  have hFi : Integrable F μ := integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => hsecond i j
  have hBi : Integrable B μ := integrable_finsetSum _ fun j _ => hfirst j
  have hFeq : (∫ x, F x ∂μ) = ∑ i, ∑ j, ∫ x, u x *
      fderiv ℝ (fderiv ℝ (fun y => A i j y * (ρ y * φ y))) x (w j) (v i) ∂μ := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hsecond i j))]
    exact Finset.sum_congr rfl (fun i _ => integral_finsetSum _ (fun j _ => hsecond i j))
  have hBeq : (∫ x, B x ∂μ) = ∑ j, ∫ x, u x *
      fderiv ℝ (fun y => b j y * (ρ y * φ y)) x (w j) ∂μ :=
    integral_finsetSum _ (fun j _ => hfirst j)
  have hsub : (∫ x, -F x - B x ∂μ) = (∫ x, -F x ∂μ) - ∫ x, B x ∂μ :=
    integral_sub hFi.neg hBi
  have hsub2 : (∫ x, (-F x - B x) - u x * fderiv ℝ (fun y => ρ y * φ y) x e ∂μ) =
      (∫ x, -F x - B x ∂μ) - ∫ x, u x * fderiv ℝ (fun y => ρ y * φ y) x e ∂μ :=
    integral_sub (hFi.neg.sub hBi) htime
  rw [← hFeq, ← hBeq, ← integral_neg, ← hsub, ← hsub2]
  apply integral_congr_ae
  filter_upwards with x
  dsimp only [F, B]
  simp only [← Finset.mul_sum, ← mul_neg, ← mul_sub, hpoint]

end RicciFlow.Analysis
