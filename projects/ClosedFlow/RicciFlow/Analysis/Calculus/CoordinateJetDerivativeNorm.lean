/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.CoordinateJetNorm
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Norm bounds for nested actual derivatives and coordinate components -/
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace RicciFlow.Analysis.Calculus
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- Nested actual derivative operator norms combine their orders exactly. -/
theorem norm_iteratedFDeriv_iteratedFDeriv (f : E → F) (x : E) (m k : ℕ) :
    ‖iteratedFDeriv ℝ m (iteratedFDeriv ℝ k f) x‖ = ‖iteratedFDeriv ℝ (m + k) f x‖ := by
  induction k generalizing m with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left]
    simp
  | succ k ih =>
    rw [iteratedFDeriv_succ_eq_comp_left]
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) F).symm
    rw [L.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (fderiv ℝ (iteratedFDeriv ℝ k f)) x m]
    rw [norm_iteratedFDeriv_fderiv]
    have he : m + 1 + k = m + (k + 1) := by omega
    exact (ih (m + 1)).trans (congrArg (fun j : ℕ => ‖iteratedFDeriv ℝ j f x‖) he)

/-- Differentiating a fixed directional derivative costs exactly one order
and the norm of that direction. -/
theorem norm_iteratedFDeriv_directional_le {f : E → F} {x : E} (m : ℕ)
    (hf : ContDiffAt ℝ (m + 1) f x) (v : E) :
    ‖iteratedFDeriv ℝ m (fun y => fderiv ℝ f y v) x‖ ≤
      ‖v‖ * ‖iteratedFDeriv ℝ (m + 1) f x‖ := by
  have hd : ContDiffAt ℝ m (fderiv ℝ f) x :=
    hf.fderiv_right (by norm_cast)
  simpa only [norm_iteratedFDeriv_fderiv] using
    norm_iteratedFDeriv_clm_apply_const hd (le_refl (m : ℕ∞ω))

/-- Higher derivatives of an actual basis component are bounded by the
actual derivative of the combined order, without a dimension factor. -/
theorem norm_iteratedFDeriv_coordinateJetComponent_le
    {G ι : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [Fintype ι]
    (e : OrthonormalBasis ι ℝ G) (m k : ℕ) {f : G → ℝ} {x : G}
    (hf : ContDiffAt ℝ (m + k) f x) (v : Fin k → ι) :
    ‖iteratedFDeriv ℝ m (coordinateJetComponent e k f v) x‖ ≤
      ‖iteratedFDeriv ℝ (m + k) f x‖ := by
  let L : (G [×k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.id ℝ (G [×k]→L[ℝ] ℝ)).flipMultilinear (fun i => e (v i))
  have hL : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro T
    change ‖T (fun i => e (v i))‖ ≤ 1 * ‖T‖
    simpa only [e.norm_eq_one, Finset.prod_const_one, mul_one,
      one_mul] using T.le_opNorm (fun i => e (v i))
  have hd : ContDiffAt ℝ m (iteratedFDeriv ℝ k f) x :=
    hf.iteratedFDeriv_right (by norm_cast)
  have h := L.norm_iteratedFDeriv_comp_left hd (le_refl (m : ℕ∞ω))
  have hh := mul_le_mul_of_nonneg_right hL (norm_nonneg (iteratedFDeriv ℝ m
    (iteratedFDeriv ℝ k f) x))
  change ‖iteratedFDeriv ℝ m (coordinateJetComponent e k f v) x‖ ≤ _ at h
  rw [norm_iteratedFDeriv_iteratedFDeriv] at h hh
  simpa only [one_mul] using h.trans hh

end RicciFlow.Analysis.Calculus
