/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCofactor

/-! # Differential estimates for a holomorphic quotient -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- The local section data use bounds on smooth quantities
before division. Q is frozen at the center of this chart. -/
def nativeDiscSectionData {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : E → ℂ) (b f : E → E) (x : E) (A C Q : ℝ) : Prop :=
  let U := ball x (A * Q)
  let W := nativeDiscNumerator s b
  AnalyticOnNhd ℂ s U ∧ AnalyticOnNhd ℂ b U ∧ EqOn (s • f) b U ∧
  Q ≤ C * ‖(W x).det‖ ^ 2 ∧
  ∀ z ∈ U, Q ≤ C * ‖s z‖ ^ 2 ∧ ‖s z‖ ≤ C ∧ ‖W z‖ ≤ C ∧
    ‖fderiv ℂ (fun w => s w ^ 2) z‖ ≤ C ∧ ‖fderiv ℂ W z‖ ≤ C

/-- Differentiate the equation l G = W in an arbitrary normed
target, including the space of complex linear differentials. -/
def nativeDiscQuotientContract : Prop :=
  ∀ {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (l : E → ℂ) (G W : E → V) (x : E) (Q C : ℝ),
    Q ∈ Ioc (0 : ℝ) 1 → 0 < C → Q ≤ C * ‖l x‖ →
    DifferentiableAt ℂ l x → DifferentiableAt ℂ G x → l • G =ᶠ[𝓝 x] W →
    ‖W x‖ ≤ C → ‖fderiv ℂ l x‖ ≤ C → ‖fderiv ℂ W x‖ ≤ C →
    ‖G x‖ ≤ C ^ 2 / Q ∧ ‖fderiv ℂ G x‖ ≤ (C ^ 2 + C ^ 4) / Q ^ 2

/-- Keep Q frozen while differentiating. The second term in
the product rule costs one further inverse power of Q. -/
theorem native_disc_quotient : nativeDiscQuotientContract := by
  intro E V _ _ _ _ l G W x Q C hq hc hl hdl hdg he hw hdl' hdw
  have ha := hq.1
  have hid : l x • G x = W x := he.eq_of_nhds
  have hG : ‖G x‖ * Q ≤ C ^ 2 := by
    calc
      _ ≤ ‖G x‖ * (C * ‖l x‖) := mul_le_mul_of_nonneg_left hl (norm_nonneg _)
      _ = C * ‖W x‖ := by rw [← hid, norm_smul]; ring
      _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_left hw hc.le
  refine ⟨(le_div_iff₀ ha).mpr hG, (le_div_iff₀ (pow_pos ha 2)).mpr ?_⟩
  have hh := (hdl.hasFDerivAt.smul hdg.hasFDerivAt).congr_of_eventuallyEq he.symm
  have hd : ‖l x‖ * ‖fderiv ℂ G x‖ ≤ C + C * ‖G x‖ := by
    have hsub := eq_sub_of_add_eq hh.fderiv.symm
    rw [← norm_smul, hsub]
    apply (norm_sub_le _ _).trans
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact add_le_add hdw (mul_le_mul_of_nonneg_right hdl' (norm_nonneg _))
  calc
    _ = Q * (‖fderiv ℂ G x‖ * Q) := by ring
    _ ≤ (C * ‖l x‖) * (‖fderiv ℂ G x‖ * Q) :=
      mul_le_mul_of_nonneg_right hl (by positivity)
    _ = C * (‖l x‖ * ‖fderiv ℂ G x‖) * Q := by ring
    _ ≤ C * (C + C * ‖G x‖) * Q := by gcongr
    _ = C ^ 2 * Q + C ^ 2 * (‖G x‖ * Q) := by ring
    _ ≤ C ^ 2 * 1 + C ^ 2 * C ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hq.2 (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hG (sq_nonneg _))
    _ = _ := by ring

end DifferentialGeometry.PDE.RicciFlow
end
