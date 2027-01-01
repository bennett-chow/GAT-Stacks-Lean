/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Analysis.Calculus.LocalExtrema
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # A holomorphic lower support on a complex line

At the contact point the log squared modulus of the numerator contributes
nothing to the Laplacian. We only differentiate the support.
-/

open Filter InnerProductSpace Laplacian
open scoped Topology

/-- Restrict to a real line and use the one-variable second derivative test. -/
theorem IsLocalMax.hessian_line_nonpos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (hm : IsLocalMax f 0) (hf : ContDiffAt ℝ 2 f 0)
    (v : E) : iteratedFDeriv ℝ 2 f 0 ![v, v] ≤ 0 := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ v
  have hz : L 0 = 0 := map_zero L
  have hmax : IsLocalMax (f ∘ L) 0 :=
    (show IsLocalMax f (L 0) by rwa [hz]).comp_continuous L.continuous.continuousAt
  have hc : ContinuousAt (f ∘ L) 0 :=
    (show ContinuousAt f (L 0) by rw [hz]; exact hf.continuousAt).comp
      L.continuous.continuousAt
  have h₂ : iteratedDeriv 2 (f ∘ L) 0 ≤ 0 := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
      hmax.deriv_deriv_nonpos hc
  obtain ⟨U, ho, h0, hu⟩ := hf.contDiffOn' le_rfl (by simp)
  simp only [Set.insert_eq_of_mem (Set.mem_univ _), Set.univ_inter] at hu
  have hU : L 0 ∈ U := hz.symm ▸ h0
  have pre := ho.preimage L.continuous
  have comp := L.iteratedFDerivWithin_comp_right hu ho.uniqueDiffOn pre.uniqueDiffOn
    hU (i := 2) le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ pre (show (0 : ℝ) ∈ L ⁻¹' U from hU),
    iteratedFDerivWithin_of_isOpen _ ho hU, hz] at comp
  rw [iteratedDeriv_eq_iteratedFDeriv, comp,
    ContinuousMultilinearMap.compContinuousLinearMap_apply] at h₂
  have e : (fun _ : Fin 2 => L 1) = ![v, v] := by
    funext i
    fin_cases i <;> simp [L]
  rwa [e] at h₂

/-- The Euclidean Laplacian on a complex line is the sum of the two real
second derivatives. -/
theorem IsLocalMax.complex_laplacian_nonpos {f : ℂ → ℝ} (hm : IsLocalMax f 0)
    (hf : ContDiffAt ℝ 2 f 0) : Δ f 0 ≤ 0 := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  exact add_nonpos (hm.hessian_line_nonpos hf 1) (hm.hessian_line_nonpos hf Complex.I)

/-- A local support of the form log of a squared holomorphic numerator
minus the log length of a vector field, with a pole correction. The
function F being supported need not even be differentiable. -/
theorem Complex.laplacian_le_of_log_support {F g p : ℂ → ℝ} {a : ℂ → ℂ} {δ : ℝ}
    (ha : AnalyticAt ℂ a 0) (hne : a 0 ≠ 0) (hg : ContDiffAt ℝ 2 g 0)
    (hp : ContDiffAt ℝ 2 p 0)
    (eq : 2 * Real.log ‖a 0‖ - g 0 = F 0)
    (le : ∀ᶠ z in 𝓝 0, 2 * Real.log ‖a z‖ - g z ≤ F z)
    (hm : IsLocalMax (fun z => F z + δ * p z) 0) :
    -(Δ g 0) ≤ -(δ * Δ p 0) := by
  let u : ℂ → ℝ := (2 : ℝ) • (fun z => Real.log ‖a z‖)
  have hu : HarmonicAt u 0 := (ha.harmonicAt_log_norm hne).const_smul
  have hp' : ContDiffAt ℝ 2 (δ • p) 0 := hp.const_smul δ
  have hd : ContDiffAt ℝ 2 (u - g) 0 := hu.1.sub hg
  have hmax : IsLocalMax (u - g + δ • p) 0 := by
    filter_upwards [le, hm] with z hz h
    change 2 * Real.log ‖a z‖ - g z + δ * p z ≤ 2 * Real.log ‖a 0‖ - g 0 + δ * p 0
    rw [eq]
    exact (add_le_add_left hz _).trans h
  have h := hmax.complex_laplacian_nonpos (hd.add hp')
  rw [hd.laplacian_add hp', hu.1.laplacian_sub hg,
    laplacian_smul δ hp, hu.2.eq_of_nhds, Pi.zero_apply, smul_eq_mul] at h
  linarith
