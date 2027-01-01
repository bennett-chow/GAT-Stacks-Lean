/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeTraceVariation

/-! # The signed trace on convex chart regions -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- The operator is the same in every frame normalized at the point.
Both operator bounds use the fixed coordinate norm. -/
def nativePatchTraceBounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Set E) (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (Q : E → (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ) (B : ℝ) : Prop :=
  (∀ x ∈ V, ∀ d : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
    Matrix.of (fun i j => G x (d i) (d j)) = 1 → Q x = nativeFrozenTraceMap d) ∧
    (∀ x ∈ V, ‖Q x‖ ≤ B) ∧ ∀ x ∈ V, ∀ y ∈ V, ‖Q x - Q y‖ ≤ B * ‖x - y‖

/-- The bounds on the signed trace of the Hessian need only
hold on the open patch W. The conclusion uses the ambient Hessian. -/
def nativePatchControl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Set E) (Q : E → (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ) (A r : ℝ) : Prop :=
  ∀ W : Set E, IsOpen W → W.Nonempty → W ⊆ V →
    (∀ x ∈ W, ∀ y ∈ W, ‖x - y‖ ≤ r) →
    ∀ (u : E → ℝ) (C : ℝ), ContDiff ℝ ∞ u → HasCompactSupport u →
      tsupport u ⊆ W → 0 ≤ C → (∀ x ∈ W, |u x| ≤ C) →
      let f := fun x => Q x (fderiv ℝ (fderiv ℝ u) x)
      (∀ x ∈ W, |f x| ≤ C) →
      (∀ x ∈ W, ∀ y ∈ W, |f x - f y| ≤ C * Real.sqrt ‖x - y‖) →
      nativeHessianBound univ (A * C) u

/-- The componentwise first derivative bound gives both
metric and trace operator Lipschitz estimates on the convex region. -/
def nativeLocalTraceContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] (R : ℝ), 1 ≤ R →
    ∃ B : ℝ, 1 ≤ B ∧
    ∀ (U V : Set E) (G : E → E →L[ℝ] E →L[ℝ] ℝ), nativePositiveChart U G →
      nativeFrameCover U G → V ⊆ U → Convex ℝ V →
      (∀ z ∈ V, (∀ a, ‖a‖ ^ 2 ≤ R * G z a a ∧ G z a a ≤ R * ‖a‖ ^ 2) ∧
        ∀ a d v : E, ‖a‖ ≤ 1 → ‖d‖ ≤ 1 → ‖v‖ ≤ 1 →
          |fderiv ℝ (fun q => G q a d) z v| ≤ R) →
      (∀ x ∈ V, ∀ y ∈ V, ‖G x - G y‖ ≤ R * ‖x - y‖) ∧
      ∃ d : E → Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
        (∀ x ∈ V, Matrix.of (fun i j => G x (d x i) (d x j)) = 1) ∧
          nativePatchTraceBounds V G (fun x => nativeFrozenTraceMap (d x)) B

/-- Derive operator norm control by testing all three slots
on unit vectors. Resolve any second frame at the very same point
to identify the trace without any frame regularity. -/
theorem native_local_trace : nativeLocalTraceContract := by
  intro E _ _ _ _ R hr
  obtain ⟨B, hb, hv⟩ := native_trace_variation E R hr
  have hR := zero_le_one.trans hr
  have hB := zero_le_one.trans hb
  have hle := le_mul_of_one_le_right hB hr
  refine ⟨B * R, hb.trans hle, ?_⟩
  intro U V G hg hf hs hc h
  have hl (x : E) (hx : x ∈ V) (y : E) (hy : y ∈ V) :
      ‖G x - G y‖ ≤ R * ‖x - y‖ := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro a ha
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro b hb'
    change ‖G x a b - G y a b‖ ≤ _
    refine hc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun p => G p a b)
      (fun z hz => (hg.1.2.1 z (hs hz) a b).differentiableAt (by simp)) ?_ hy hx
    intro z hz
    exact ContinuousLinearMap.opNorm_le_of_unit_norm hR fun v hv' =>
      (h z hz).2 a b v ha.le hb'.le hv'.le
  have hex (x : E) : ∃ e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
      x ∈ V → Matrix.of (fun i j => G x (e i) (e j)) = 1 := by
    by_cases hx : x ∈ V
    · obtain ⟨e, he⟩ := hf x (hs hx)
      exact ⟨e, fun _ => he⟩
    exact ⟨Module.finBasis ℝ E, fun h' => (hx h').elim⟩
  choose d hd using hex
  have ht (x : E) (hx : x ∈ V) := hv (G x) (d x) (hd x hx) (h x hx).1
  refine ⟨hl, d, hd, ?_, fun x hx => (ht x hx).2.1.trans hle, ?_⟩
  · intro x hx e he
    have ht' := (ht x hx).2.2 (G x) e he (h x hx).1 (hg.1.2.2.1 x (hs hx))
    rw [sub_self, norm_zero, mul_zero] at ht'
    exact sub_eq_zero.mp (norm_le_zero_iff.mp ht')
  intro x hx y hy
  have ht' := (ht x hx).2.2 (G y) (d y) (hd y hy) (h y hy).1 (hg.1.2.2.1 y (hs hy))
  rw [mul_assoc]
  exact ht'.trans (mul_le_mul_of_nonneg_left (hl x hx y hy) hB)

end DifferentialGeometry.PDE.RicciFlow
end
