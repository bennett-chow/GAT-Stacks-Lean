/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Pointwise cancellation of a second-order formal adjoint

If the drift cancels the divergence of the principal coefficients, the formal
adjoint is exactly the negative divergence of the test-function flux. The
weighted version includes the derivative of a time-dependent density. Neither
identity differentiates a weak solution or assumes any regularity of one.

The two finite index types need not agree, and no symmetry, ellipticity,
positivity of the density, or finite dimensionality of the ambient space is used.
The geometric application supplies these separately for its actual metric.
-/

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace RicciFlow.Analysis

/-- A divergence law for the coefficients cancels the coefficient derivatives
in the formal adjoint. Only the coefficients and the test are differentiated. -/
theorem second_order_adjoint_eq_divergence
    {𝕜 E ι κ : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι] [Fintype κ]
    {Ω : Set E} (hΩ : IsOpen Ω)
    {A : ι → κ → E → 𝕜} {b : κ → E → 𝕜}
    (hA : ∀ i j, ContDiffOn 𝕜 2 (A i j) Ω)
    (v : ι → E) (w : κ → E)
    (hdiv : ∀ y ∈ Ω, ∀ j, (∑ i, fderiv 𝕜 (A i j) y (v i)) + b j y = 0)
    {φ : E → 𝕜} (hφ : ContDiffOn 𝕜 2 φ Ω) {x : E} (hx : x ∈ Ω) :
    -(∑ i, ∑ j, fderiv 𝕜 (fderiv 𝕜 (fun y => A i j y * φ y)) x (w j) (v i)) -
      (∑ j, fderiv 𝕜 (fun y => b j y * φ y) x (w j)) =
        -(∑ i, ∑ j, fderiv 𝕜 (fun y => A i j y * fderiv 𝕜 φ y (v i)) x (w j)) := by
  classical
  let ψ : ι → κ → E → 𝕜 := fun i j y => fderiv 𝕜 (fun z => A i j z * φ z) y (v i)
  have hψ (i : ι) (j : κ) : ContDiffOn 𝕜 1 (ψ i j) Ω :=
    (((hA i j).mul hφ).fderiv_of_isOpen hΩ (by norm_num)).clm_apply contDiffOn_const
  have hb (j : κ) : ContDiffOn 𝕜 1 (b j) Ω := by
    have hd : ContDiffOn 𝕜 1 (fun y => -(∑ i, fderiv 𝕜 (A i j) y (v i))) Ω :=
      (ContDiffOn.sum fun i _ => ((hA i j).fderiv_of_isOpen hΩ (by norm_num)).clm_apply
        contDiffOn_const).neg
    apply hd.congr
    intro y hy
    linear_combination hdiv y hy j
  have hf (i : ι) (j : κ) : ContDiffOn 𝕜 1
      (fun y => A i j y * fderiv 𝕜 φ y (v i)) Ω :=
    ((hA i j).of_le (by norm_num)).mul
      ((hφ.fderiv_of_isOpen hΩ (by norm_num)).clm_apply contDiffOn_const)
  have hcancel (j : κ) :
      (fun y => (∑ i, ψ i j y) + b j y * φ y) =ᶠ[𝓝 x]
        (fun y => ∑ i, A i j y * fderiv 𝕜 φ y (v i)) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    have hprod (i : ι) : ψ i j y = fderiv 𝕜 (A i j) y (v i) * φ y +
        A i j y * fderiv 𝕜 φ y (v i) := by
      dsimp only [ψ]
      rw [fderiv_fun_mul (((hA i j).contDiffAt (hΩ.mem_nhds hy)).differentiableAt
        (by norm_num)) ((hφ.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num))]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    simp_rw [hprod, Finset.sum_add_distrib, ← Finset.sum_mul]
    linear_combination φ y * hdiv y hy j
  have hd (j : κ) :
      (∑ i, fderiv 𝕜 (fderiv 𝕜 (fun y => A i j y * φ y)) x (w j) (v i)) +
        fderiv 𝕜 (fun y => b j y * φ y) x (w j) =
          ∑ i, fderiv 𝕜 (fun y => A i j y * fderiv 𝕜 φ y (v i)) x (w j) := by
    have hdψ (i : ι) := ((hψ i j).contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
    have hdb := (((hb j).mul (hφ.of_le (by norm_num))).contDiffAt
      (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
    have hdf (i : ι) := ((hf i j).contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
    have he := congrArg (fun L : E →L[𝕜] 𝕜 => L (w j)) (hcancel j).fderiv_eq
    rw [fderiv_fun_add (DifferentiableAt.fun_sum (fun i _ => hdψ i)) hdb,
      fderiv_fun_sum (fun i _ => hdψ i), fderiv_fun_sum (fun i _ => hdf i)] at he
    simp only [add_apply, sum_apply] at he
    have hdψeq (i : ι) : fderiv 𝕜 (ψ i j) x (w j) =
        fderiv 𝕜 (fderiv 𝕜 (fun y => A i j y * φ y)) x (w j) (v i) := by
      dsimp only [ψ]
      rw [fderiv_clm_apply
        (((((hA i j).mul hφ).contDiffAt (hΩ.mem_nhds hx)).fderiv_right
          (m := 1) (by norm_num)).differentiableAt one_ne_zero)
          (differentiableAt_const (v i))]
      simp
    simpa only [hdψeq] using he
  have hsum := congrArg (fun f : κ → 𝕜 => ∑ j, f j) (funext hd)
  simp only [Finset.sum_add_distrib] at hsum
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j =>
    fderiv 𝕜 (fun y => A i j y * fderiv 𝕜 φ y (v i)) x (w j))]
  linear_combination -hsum

/-- Weighted space-time adjoint cancellation, with the volume rate exposed explicitly. -/
theorem weighted_parabolic_adjoint_eq_divergence
    {𝕜 E ι κ : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι] [Fintype κ]
    {Ω : Set E} (hΩ : IsOpen Ω)
    {A : ι → κ → E → 𝕜} {b : κ → E → 𝕜} {ρ : E → 𝕜}
    (hA : ∀ i j, ContDiffOn 𝕜 2 (fun y => A i j y * ρ y) Ω)
    (v : ι → E) (w : κ → E) (e : E)
    (hdiv : ∀ y ∈ Ω, ∀ j,
      (∑ i, fderiv 𝕜 (fun z => A i j z * ρ z) y (v i)) + b j y * ρ y = 0)
    {φ : E → 𝕜} (hφ : ContDiffOn 𝕜 2 φ Ω) {x : E} (hx : x ∈ Ω)
    (hρ : DifferentiableAt 𝕜 ρ x) {c : 𝕜}
    (ht : fderiv 𝕜 ρ x e = c * ρ x) :
    -(∑ i, ∑ j, fderiv 𝕜 (fderiv 𝕜 (fun y => A i j y * (ρ y * φ y)))
      x (w j) (v i)) -
      (∑ j, fderiv 𝕜 (fun y => b j y * (ρ y * φ y)) x (w j)) -
      fderiv 𝕜 (fun y => ρ y * φ y) x e =
        -(∑ i, ∑ j, fderiv 𝕜 (fun y => A i j y * ρ y * fderiv 𝕜 φ y (v i))
          x (w j)) - ρ x * fderiv 𝕜 φ x e - c * ρ x * φ x := by
  have hspace := second_order_adjoint_eq_divergence hΩ hA v w hdiv hφ hx
  have htime : fderiv 𝕜 (fun y => ρ y * φ y) x e =
      c * ρ x * φ x + ρ x * fderiv 𝕜 φ x e := by
    rw [fderiv_fun_mul hρ ((hφ.contDiffAt (hΩ.mem_nhds hx)).differentiableAt
      (by norm_num))]
    simp only [add_apply, smul_apply, smul_eq_mul, ht]
    ring
  simp only [mul_assoc] at hspace ⊢
  rw [hspace, htime]
  ring

end RicciFlow.Analysis
