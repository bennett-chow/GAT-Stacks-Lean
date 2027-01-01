/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDirectionSource

/-! # Metric jets from complex line evaluations -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Both pairings are symmetric and smooth on the open set.
The line identity controls the full bilinear jet in operator norm. -/
def nativeMetricJetLiftContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : Set E) (G Θ : E → E →L[ℝ] E →L[ℝ] ℝ) (u : E → ℝ), IsOpen U →
    (∀ z ∈ U, ContDiffAt ℝ ∞ G z) →
    (∀ z ∈ U, ∀ a b, G z a b = G z b a) →
    (∀ z ∈ U, ∀ a b, Θ z a b = Θ z b a) →
    (∀ z ∈ U, ∀ v, G z v v = Θ z v v +
      (fderiv ℝ (fderiv ℝ u) z v v +
        fderiv ℝ (fderiv ℝ u) z (Complex.I • v) (Complex.I • v)) / 2) →
    ∀ (k : ℕ) (C D : ℝ), 0 ≤ C → 0 ≤ D →
      nativeJetBound U C (k + 2) u → nativeJetBound U D k Θ →
      nativeJetBound U (D + C) k G

open private jet_zero jet_congr from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition
open private half_operator from RicciFlow.Geometry.Flow.RicciFlow.NativeCutoffTrace
open private jet_contract from RicciFlow.Geometry.Flow.RicciFlow.NativeCompactJets
open private jet_plus from RicciFlow.Geometry.Flow.RicciFlow.NativePoissonCharts

section Lift

variable {E F Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {U : Set E} {C : ℝ} {k : ℕ}

private theorem operator_jets (ho : IsOpen U) (hc : 0 ≤ C) (T : E → F →L[ℝ] Z)
    (hs : ∀ z ∈ U, ContDiffAt ℝ ∞ T z)
    (he : ∀ v, ‖v‖ ≤ 1 → nativeJetBound U C k (fun x => T x v)) :
    nativeJetBound U C k T := by
  induction k generalizing T with
  | zero =>
    have h : nativeHalfBound U C T :=
      half_operator hc fun v hv => ⟨(he v hv).2.1, (he v hv).2.2⟩
    exact ⟨hs, h.1, h.2⟩
  | succ k ih =>
    refine ⟨ih T hs (fun v hv => (he v hv).1), ?_⟩
    intro w hw
    refine ih _ (fun x hx =>
      ((hs x hx).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const) ?_
    intro v hv
    refine jet_congr ho ((he v hv).2 w hw) ?_
    intro x hx
    dsimp only
    rw [fderiv_clm_apply ((hs x hx).differentiableAt (by simp)) (differentiableAt_const v)]
    simp

private theorem derivative_jets (ho : IsOpen U) (hc : 0 ≤ C) {f : E → F}
    (h : nativeJetBound U C (k + 1) f) :
    nativeJetBound U C k (fderiv ℝ f) :=
  operator_jets ho hc _ (fun x hx => ((jet_zero h).1 x hx).fderiv_right (by simp)) h.2

private theorem eval_jets (ho : IsOpen U) {T : E → F →L[ℝ] Z}
    (h : nativeJetBound U C k T) {v : F} (hv : ‖v‖ ≤ 1) :
    nativeJetBound U C k (fun x => T x v) :=
  jet_contract ho (ContinuousLinearMap.apply ℝ Z v)
    (fun L => (L.le_opNorm_of_le hv).trans (mul_one _).le) h

end Lift

/-- Polarize before controlling the norm of either slot. Rotation
is isometric, so the two terms of the average cost just one jet. -/
theorem native_metric_jet_lift : nativeMetricJetLiftContract := by
  intro E _ _ U G Θ u ho hg hgs hts h k C D hc hd hu ht
  refine operator_jets ho (add_nonneg hd hc) G hg ?_
  intro a ha
  refine operator_jets ho (add_nonneg hd hc) (fun z => G z a)
    (fun z hz => (hg z hz).clm_apply contDiffAt_const) ?_
  intro b hb
  have hh := derivative_jets ho hc (derivative_jets ho hc hu)
  have h₁ := eval_jets ho (eval_jets ho hh ha) hb
  have hi (v : E) (hv : ‖v‖ ≤ 1) : ‖Complex.I • v‖ ≤ 1 := by simpa [norm_smul] using hv
  have h₂ := eval_jets ho (eval_jets ho hh (hi a ha)) (hi b hb)
  have h₃ := native_jet_smul (1 / 2 : ℝ) (jet_plus ho h₁ h₂)
  rw [show ‖(1 / 2 : ℝ)‖ * (C + C) = C by norm_num; ring] at h₃
  refine jet_congr ho (jet_plus ho (eval_jets ho (eval_jets ho ht ha) hb) h₃) ?_
  intro z hz
  have he := h z hz (a + b)
  rw [smul_add] at he
  simp only [map_add, add_apply] at he
  have hs := ((jet_zero hu).1 z hz).isSymmSndFDerivAt (by simp)
  simp only [Pi.smul_apply, smul_eq_mul]
  linarith only [he, h z hz a, h z hz b, hgs z hz a b, hts z hz a b, hs a b,
    hs (Complex.I • a) (Complex.I • b)]

end DifferentialGeometry.PDE.RicciFlow
end
