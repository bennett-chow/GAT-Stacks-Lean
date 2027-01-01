/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscInverse
import OriginalDiscEllipticitySources

/-! # Uniform inverse radii for the projection height -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Choose both radii before the height, chart or center. The
second derivative is in holomorphic coordinates. The open source
remains inside the given larger chart ball. -/
def nativeDiscRadiusContract : Prop :=
  ∀ (A M L : ℝ), 0 < A → 0 < M → 0 < L →
    ∃ a c : ℝ, a ∈ Ioc (0 : ℝ) A ∧ c ∈ Ioc (0 : ℝ) 1 ∧
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [Nontrivial E]
      (n : ℕ) (Q : ℝ) (f : E → E) (x : E) (D : E ≃L[ℂ] E),
      Q ∈ Ioc (0 : ℝ) 1 → HasFDerivAt f (D : E →L[ℂ] E) x →
      ‖(D.symm : E →L[ℂ] E)‖ ≤ M / Q ^ n →
      AnalyticOnNhd ℂ f (ball x (A * Q)) →
      (∀ z ∈ ball x (A * Q), ‖fderiv ℂ (fderiv ℂ f) z‖ ≤ L / Q ^ 2) →
      ball x (a * Q ^ (n + 2)) ⊆ ball x (A * Q) ∧
      ∃ B, nativeDiscInverse f x D (a * Q ^ (n + 2)) (2 * (c * Q ^ (2 * n + 2))) B

private theorem power_scales (n : ℕ) (M L a c Q : ℝ)
    (hm : 0 < M) (hl : 0 < L) (hq : 0 < Q)
    (ha : a ≤ 1 / (2 * L * M)) (hc : c ≤ a / (8 * M)) :
    4 * (M / Q ^ n) * (2 * (c * Q ^ (2 * n + 2))) ≤ a * Q ^ (n + 2) ∧
    L / Q ^ 2 * (a * Q ^ (n + 2)) ≤ 1 / (2 * (M / Q ^ n)) := by
  have hu := (le_div_iff₀ (by positivity : 0 < 2 * L * M)).mp ha
  have hv := (le_div_iff₀ (by positivity : 0 < 8 * M)).mp hc
  rw [show 2 * n + 2 = n + (n + 2) by omega, pow_add Q n (n + 2), pow_add Q n 2]
  constructor
  · calc
      _ = c * (8 * M) * (Q ^ n * Q ^ 2) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hv (by positivity)
  · calc
      _ = a * (2 * L * M) * (1 / (2 * (M / Q ^ n))) := by field_simp
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hu

/-- Take the derivative difference on the larger ball before
restricting to the source of the quantitative inverse. -/
theorem native_disc_radius : nativeDiscRadiusContract := by
  intro A M L hA hM hL
  let a := min A (1 / (2 * L * M))
  let c := min 1 (a / (8 * M))
  have ha : 0 < a := by unfold a; positivity
  have hc : 0 < c := by unfold c; positivity
  refine ⟨a, c, ⟨ha, min_le_left _ _⟩, ⟨hc, min_le_left _ _⟩, ?_⟩
  intro E _ _ _ _ n Q f x D hQ hd hD hf h2
  have hq := hQ.1
  have hpow : Q ^ (n + 2) ≤ Q := by
    simpa only [pow_one] using pow_le_pow_of_le_one hq.le hQ.2 (show 1 ≤ n + 2 by omega)
  have hsub : ball x (a * Q ^ (n + 2)) ⊆ ball x (A * Q) :=
    ball_subset_ball (mul_le_mul (min_le_left _ _) hpow (by positivity) hA.le)
  obtain ⟨hb, hv⟩ := power_scales n M L a c Q hM hL hq (min_le_right _ _) (min_le_right _ _)
  refine ⟨hsub, native_disc_inverse f x D (M / Q ^ n) _ _ (by positivity)
    (by positivity) (by positivity) hb hd hD (fun z hz => hf z (hsub hz)) ?_⟩
  intro z hz
  have h := (convex_ball x (A * Q)).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (hf y hy).fderiv.differentiableAt) h2
    (mem_ball_self (by positivity)) (hsub hz)
  rw [hd.fderiv] at h
  have hz' : ‖z - x‖ < a * Q ^ (n + 2) := by rwa [← dist_eq_norm]
  exact h.trans ((mul_le_mul_of_nonneg_left hz'.le (by positivity)).trans hv)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_radius))

end DifferentialGeometry.PDE.RicciFlow
end
