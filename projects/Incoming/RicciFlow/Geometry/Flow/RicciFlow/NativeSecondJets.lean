/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeLocalTrace

/-! # Hessian bounds and the second chart jet -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Combine a first jet bound with the actual Hessian bound. -/
def nativeSecondJetsContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (W : Set E)
    (C D : ℝ) (u : E → ℝ), 0 ≤ D → nativeJetBound W C 1 u →
    nativeHessianBound W D u → nativeJetBound W (max C D) 2 u

open private jet_mono from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

section Jets

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {U V : Set E} {C : ℝ} {k : ℕ}

/-- Restrict a jet without changing any of the derivative bounds. -/
theorem native_jet_restrict (h : V ⊆ U) {u : E → F} (hu : nativeJetBound U C k u) :
    nativeJetBound V C k u := by
  induction k generalizing u with
  | zero =>
    exact ⟨fun x hx => hu.1 x (h hx), fun x hx => hu.2.1 x (h hx),
      fun x hx y hy => hu.2.2 x (h hx) y (h hy)⟩
  | succ k ih => exact ⟨ih hu.1, fun v hv => ih (hu.2 v hv)⟩

/-- Scaling is linear in the jet size at every order. -/
theorem native_jet_smul (t : ℝ) {u : E → F} (hu : nativeJetBound U C k u) :
    nativeJetBound U (‖t‖ * C) k (t • u) := by
  induction k generalizing u with
  | zero =>
    refine ⟨fun x hx => (hu.1 x hx).const_smul t, ?_, ?_⟩
    · intro x hx
      rw [Pi.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (hu.2.1 x hx) (norm_nonneg _)
    intro x hx y hy
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu.2.2 x hx y hy) (norm_nonneg _)
  | succ k ih =>
    refine ⟨ih hu.1, ?_⟩
    intro v hv
    rw [fderiv_const_smul_field]
    exact ih (hu.2 v hv)

end Jets

/-- The directional derivative in direction b differentiates
in direction a to the ordinary Hessian evaluated on a then b. -/
theorem native_second_jets : nativeSecondJetsContract := by
  intro E _ _ W C D u _ hu hh
  have hc := le_max_left C D
  have hd' := le_max_right C D
  refine ⟨jet_mono hu hc, ?_⟩
  intro b hb
  refine ⟨jet_mono (hu.2 b hb) hc, ?_⟩
  intro a ha
  let d := fun y => fderiv ℝ u y b
  have he (x : E) (hx : x ∈ W) : fderiv ℝ d x a = fderiv ℝ (fderiv ℝ u) x a b := by
    have ht := ((hu.1.1 x hx).fderiv_right (m := 1) (by simp)).differentiableAt_one
    unfold d
    rw [fderiv_clm_apply ht (differentiableAt_const b)]
    simp
  refine ⟨fun x hx => (((hu.2 b hb).1 x hx).fderiv_right (m := ∞) (by simp)).clm_apply
    contDiffAt_const, ?_, ?_⟩
  · intro x hx
    change ‖fderiv ℝ d x a‖ ≤ _
    rw [he x hx]
    simpa only [mul_one] using (fderiv ℝ (fderiv ℝ u) x).le_of_opNorm₂_le_of_le
      ((hh.1 x hx).trans hd') ha hb
  intro x hx y hy
  change ‖fderiv ℝ d x a - fderiv ℝ d y a‖ ≤ _
  rw [he x hx, he y hy]
  have ht := (hh.2 x hx y hy).trans (mul_le_mul_of_nonneg_right hd' (Real.sqrt_nonneg _))
  simpa only [mul_one, sub_apply] using
    (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y).le_of_opNorm₂_le_of_le ht ha hb

end DifferentialGeometry.PDE.RicciFlow
end
