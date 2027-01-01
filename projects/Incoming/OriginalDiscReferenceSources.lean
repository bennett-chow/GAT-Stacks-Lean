/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscReference
import OriginalDiscNormalizeSources

/-! # Local moving disc test from the original chart -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Center bounds in the original coordinates. The ratio is
for real Gram determinants, hence the square of the ratio
of the physical volume coefficients. -/
def nativeDiscCenterData {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (G : E →L[ℝ] E →L[ℝ] ℝ) (u : ℝ → E → ℝ) (p : E) (t c A N : ℝ) : Prop :=
  ContDiffAt ℝ 2 (u t) p ∧
  ∃ (du : ℝ) (h : E →L[ℝ] E →L[ℝ] ℝ),
    HasDerivAt (fun l => u l p) du t ∧ (Module.finrank ℝ E : ℝ) ≤ du ∧
    (∀ v w, h v w = h w v) ∧ (∀ v, v ≠ 0 → 0 < h v v) ∧
    (∀ v, h v v ≤ A * ‖v‖ ^ 2) ∧
    (Matrix.of (fun i j => G (a i) (a j))).det ≤
      N * (Matrix.of (fun i j => h (a i) (a j))).det ∧
    ∀ v, nativeDiscLevi (u t) p v + c * h v v ≤ G v v

/-- The full disc test from the local equation, strict barrier,
volume bound and inverse derivative estimate at the center. -/
def nativeDiscLocalTestContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Z : E → E) (s : E → ℂ) (b : E → E) (U : Set E)
    (f D u : ℝ → E → ℝ) (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (a : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (x : E)
    (r t c A N d M q κ : ℝ),
    let W := ball x (2 * r)
    nativeDiscSectionBranch Z s b W → MapsTo Z W U →
    nativeDiscLocalFlow f D G a U t → ContinuousOn G U →
    (∀ p ∈ U, ContDiffAt ℝ 2 (f t) p ∧ ∀ v, G p v v = nativeDiscLevi (f t) p v) →
    0 < r → 0 < c → 0 ≤ A → 0 ≤ N → 0 < q → 0 < κ →
    ‖fderiv ℂ Z x‖ ≤ M / q → 1 - κ * Real.log q ≤ u t (Z x) →
    nativeDiscCenterData a (G (Z x)) u (Z x) t c A (N * Real.exp (d * u t (Z x))) →
    ∀ v : E, ‖v‖ ≤ r →
    nativeDiscChartData (fun l => f l ∘ Z) (fun l => u l ∘ Z) x v t
      (N * A * M ^ 2) (1 / c) (d + 2 / κ)

private theorem inverse_height (N d A M q κ u : ℝ) (hn : 0 ≤ N) (ha : 0 ≤ A)
    (hq : 0 < q) (hk : 0 < κ) (hu : 1 - κ * Real.log q ≤ u) :
    N * Real.exp (d * u) * (A * (M / q) ^ 2) ≤
      N * A * M ^ 2 * Real.exp ((d + 2 / κ) * u) := by
  have h : d * u - Real.log (q ^ 2) ≤ (d + 2 / κ) * u := by
    rw [Real.log_pow, Nat.cast_ofNat, add_mul, sub_eq_add_neg, div_mul_eq_mul_div]
    exact add_le_add le_rfl ((le_div_iff₀ hk).mpr (by linarith only [hu]))
  have he := Real.exp_le_exp.mpr h
  rw [Real.exp_sub, Real.exp_log (pow_pos hq 2)] at he
  calc
    _ = N * A * M ^ 2 * (Real.exp (d * u) / q ^ 2) := by rw [div_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

/-- Use the unprojected barrier at the center only. The same
pulled field supplies the line test and the normalized trace. -/
theorem native_disc_local_test : nativeDiscLocalTestContract := by
  intro E _ _ _ Z s b U f D u G a x r t c A N d M q κ W hz hm hf hg hv hr hc ha hn hq hk
    hinv hq' hu v hvr
  let w := fun z : ℂ => x + z • v
  let K := fderiv ℂ Z x
  let B := fun y => nativeDiscForm (G (Z y)) (fderiv ℂ Z y)
  obtain ⟨hB, ht, hpos, e, he, hevol⟩ :=
    native_disc_projected_metric Z s b U f D G a x r t hz hm hf hg hv hr
  have hw : MapsTo w (closedBall 0 1) W := by
    intro z h
    have h₁ : ‖z‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using h
    change dist (x + z • v) x < 2 * r
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
    have h₂ := mul_le_mul h₁ hvr (norm_nonneg _) zero_le_one
    linarith only [hr, h₂]
  have hx : x ∈ W := mem_ball_self (by positivity)
  obtain ⟨hu', du, g, hd, hdu, hs, hp, hb, hvol, hlevi⟩ := hu
  obtain ⟨hc₂, hcomp⟩ := native_disc_pullback Z (u t) x (hz.2.1 x hx).contDiffAt hu'
  have hK := (native_disc_immersion Z s b W hz x hx).1
  have href := native_disc_reference a e (G (Z x)) g K (nativeDiscLevi (u t ∘ Z) x)
    du c (N * Real.exp (d * u t (Z x))) A (M / q) hc ha hinv hK hs hp hb he hvol hdu
    (fun y => by rw [hcomp]; exact hlevi _)
  obtain ⟨hP, hV, hsym, hpd, htrace, hdet, hnorm⟩ := href
  have hwc : Continuous w := by unfold w; fun_prop
  have hw₀ : w 0 = x := by simp [w]
  refine ⟨W, e, fun l z => D l (Z (w z)), B ∘ w, du, hz.1, ht, hc₂, hw,
    hB.comp hwc.continuousOn hw, fun z h => hpos _ (hw h), ?_, hevol v hvr, hd, hP,
    ?_, nativeDiscForm g K, N * Real.exp (d * u t (Z x)), A * (M / q) ^ 2, hsym, hpd,
    htrace, by positivity, hdet, hnorm, inverse_height N d A M q κ _ hn ha hq hk hq'⟩
  · simp only [Function.comp_apply, hw₀]
    exact he
  · rw [Function.comp_apply, hw₀]
    exact hV v

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_local_test))

end DifferentialGeometry.PDE.RicciFlow
end
