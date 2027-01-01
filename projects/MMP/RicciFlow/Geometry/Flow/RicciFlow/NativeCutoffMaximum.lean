/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.FCapacityPotentialEstimates
import RicciFlow.Geometry.Flow.RicciFlow.NativeTraceProduct

/-! # A scalar maximum with a variable normalizing factor -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- At contact clear the positive denominator before differentiating.
The square estimate eliminates all first derivatives of S. -/
def nativeCutoffMaximumContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (z : E) (ρ S T D : E → ℝ)
    (A m : ℝ), ContDiffAt ℝ ∞ ρ z → ContDiffAt ℝ ∞ S z → ContDiffAt ℝ ∞ T z →
    ContDiffAt ℝ ∞ D z → D z = 1 → fderiv ℝ D z = 0 →
    m = (ρ z * S z) ^ 2 + A * T z →
    IsLocalMax (fun p => (ρ p * S p) ^ 2 + (A * T p - m) * D p) z →
    let P := nativeMetricTrace e z
    0 ≤ (ρ z) ^ 2 * S z * (2 * P S) +
      2 * ρ z * (S z) ^ 2 * P ρ +
      6 * (S z) ^ 2 * (∑ i, (fderiv ℝ ρ z (e i)) ^ 2) +
      A * P T - (ρ z * S z) ^ 2 * P D

open FCapacityCanonicalApproximation
open private trace_add from RicciFlow.Geometry.Flow.RicciFlow.NativeKahlerTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "Frame" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E

private theorem mixed_bound {n : ℕ} (r s : ℝ) (x y : Fin n → ℝ) :
    -(4 * r * s) * (∑ i, x i * y i) -
      2 * (∑ i, (r * y i + s * x i) * (r * y i + s * x i)) ≤
        6 * s ^ 2 * (∑ i, (x i) ^ 2) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  linarith only [sq_nonneg (r * y i + 2 * s * x i)]

private theorem cutoff_square (e : Frame) (z : E) (ρ S : E → ℝ)
    (hr : ContDiffAt ℝ ∞ ρ z) (hs : ContDiffAt ℝ ∞ S z) :
    nativeMetricTrace e z ((ρ * S) * (ρ * S)) ≤
      (ρ z) ^ 2 * S z * (2 * nativeMetricTrace e z S) +
      2 * ρ z * (S z) ^ 2 * nativeMetricTrace e z ρ +
      6 * (S z) ^ 2 * (∑ i, (fderiv ℝ ρ z (e i)) ^ 2) := by
  have hd : ContDiffAt ℝ ∞ (ρ * S) z := hr.mul hs
  rw [native_trace_product E e z _ _ hd hd, native_trace_product E e z _ _ hr hs,
    fderiv_mul (hr.differentiableAt (by simp)) (hs.differentiableAt (by simp))]
  simp only [Pi.mul_apply, add_apply, smul_apply, smul_eq_mul]
  have h := mixed_bound (ρ z) (S z) (fun i => fderiv ℝ ρ z (e i))
    (fun i => fderiv ℝ S z (e i))
  linarith only [h]

private theorem cutoff_linear (e : Frame) (z : E) (A m : ℝ) (T : E → ℝ)
    (ht : ContDiffAt ℝ ∞ T z) :
    nativeMetricTrace e z (fun p => A * T p - m) = A * nativeMetricTrace e z T := by
  have he : fderiv ℝ (fun p => A * T p - m) =ᶠ[𝓝 z] A • fderiv ℝ T := by
    filter_upwards [(ht.of_le (m := 1) (by simp)).eventually (by simp)] with p hp
    rw [fderiv_sub_const]
    exact fderiv_const_mul hp.differentiableAt_one A
  unfold nativeMetricTrace
  rw [he.fderiv_eq, fderiv_const_smul
    ((ht.fderiv_right (m := 1) (by simp)).differentiableAt_one)]
  simp only [smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_neg]

private theorem cutoff_trace_nonneg (e : Frame) (z : E) (f : E → ℝ)
    (hf : ContDiffAt ℝ ∞ f z) (h : IsLocalMax f z) : 0 ≤ nativeMetricTrace e z f := by
  apply neg_nonneg.mpr
  exact Finset.sum_nonpos fun i _ =>
    fderiv_fderiv_apply_self_nonpos_of_isLocalMax h (hf.of_le (by simp)) (e i)

/-- Retain the entire normalization trace. Only the terms containing
the first derivative of the component cost a square estimate. -/
theorem native_cutoff_maximum : nativeCutoffMaximumContract := by
  intro E _ _ e z ρ S T D A m hr hs ht hd h₀ h₁ hm hmax P
  let R := ρ * S
  let U := fun p => A * T p - m
  have hR : ContDiffAt ℝ ∞ (R * R) z := (hr.mul hs).mul (hr.mul hs)
  have hU : ContDiffAt ℝ ∞ U z := by unfold U; fun_prop
  have htop : IsLocalMax (R * R + U * D) z := by
    simp only [sq] at hmax
    exact hmax
  have hi := cutoff_trace_nonneg e z _ (hR.add (hU.mul hd)) htop
  have hu : nativeMetricTrace e z U = A * P T := cutoff_linear e z A m T ht
  have hz : U z = -(ρ z * S z) ^ 2 := by unfold U; rw [hm]; ring
  erw [trace_add e z hR (hU.mul hd), native_trace_product E e z U D hU hd,
    hu, h₀, hz, h₁] at hi
  simp only [zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, one_mul] at hi
  have hsq := cutoff_square e z ρ S hr hs
  unfold R P at *
  linarith only [hsq, hi]

end DifferentialGeometry.PDE.RicciFlow
end
