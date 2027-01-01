/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeLocalTrace

/-! # Cutoff errors in the signed trace -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Joint bound on values and differences without a differentiability
condition on the representative. -/
def nativeHalfBound {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (W : Set E) (C : ℝ) (f : E → F) : Prop :=
  (∀ x ∈ W, ‖f x‖ ≤ C) ∧
    ∀ x ∈ W, ∀ y ∈ W, ‖f x - f y‖ ≤ C * Real.sqrt ‖x - y‖

/-- The cost of the cutoff on the signed equation is linear
in the first jet and source bounds of the original solution. -/
def nativeCutoffTraceContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (B K : ℝ),
    1 ≤ B → 1 ≤ K → ∃ D : ℝ, 1 ≤ D ∧
    ∀ (W : Set E) (Q : E → (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ),
      (∀ z ∈ W, ∃ d : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
        Q z = nativeFrozenTraceMap d) →
      nativeHalfBound W B Q →
      ∀ (χ u : E → ℝ) (C : ℝ), 0 ≤ C → nativeJetBound W K 2 χ →
        nativeJetBound W C 1 u →
        nativeHalfBound W C (fun x => Q x (fderiv ℝ (fderiv ℝ u) x)) →
        nativeHalfBound W (D * C) (fun x => Q x (fderiv ℝ (fderiv ℝ (χ * u)) x))

section Bounds

variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : Set E} {B C : ℝ}

private theorem half_operator {T : E → F →L[ℝ] G} (hc : 0 ≤ C)
    (h : ∀ v, ‖v‖ ≤ 1 → nativeHalfBound W C (fun x => T x v)) :
    nativeHalfBound W C T := by
  refine ⟨fun x hx => ContinuousLinearMap.opNorm_le_of_unit_norm hc fun v hv =>
    (h v hv.le).1 x hx, ?_⟩
  intro x hx y hy
  exact ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    fun v hv => (h v hv.le).2 x hx y hy

private theorem half_apply {T : E → F →L[ℝ] ℝ} {v : E → F} (hb : 0 ≤ B) (hc : 0 ≤ C)
    (ht : nativeHalfBound W B T) (hv : nativeHalfBound W C v) :
    nativeHalfBound W (2 * B * C) (fun x => T x (v x)) := by
  constructor
  · intro x hx
    have h := (T x).le_of_opNorm_le_of_le (ht.1 x hx) (hv.1 x hx)
    exact h.trans (by nlinarith)
  intro x hx y hy
  have he : T x (v x) - T y (v y) =
      T x (v x - v y) + (T x - T y) (v y) := by rw [map_sub, sub_apply]; ring
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add
    ((T x).le_of_opNorm_le_of_le (ht.1 x hx) (hv.2 x hx y hy))
    ((T x - T y).le_of_opNorm_le_of_le (ht.2 x hx y hy) (hv.1 y hy))).trans_eq ?_)
  ring

private theorem half_mul {f g : E → ℝ} (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hf : nativeHalfBound W B f) (hg : nativeHalfBound W C g) :
    nativeHalfBound W (2 * B * C) (fun x => f x * g x) := by
  let m := ContinuousLinearMap.mul ℝ ℝ
  have h : nativeHalfBound W B (fun x => m (f x)) := by
    refine ⟨fun x hx => (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℝ _).trans (hf.1 x hx),
      ?_⟩
    intro x hx y hy
    rw [← map_sub]
    exact (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℝ _).trans (hf.2 x hx y hy)
  exact half_apply hb hc h hg

private theorem half_add {f g : E → ℝ} (hf : nativeHalfBound W B f)
    (hg : nativeHalfBound W C g) : nativeHalfBound W (B + C) (fun x => f x + g x) := by
  refine ⟨fun x hx => (norm_add_le _ _).trans (add_le_add (hf.1 x hx) (hg.1 x hx)), ?_⟩
  intro x hx y hy
  rw [add_sub_add_comm, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 x hx y hy) (hg.2 x hx y hy))

private theorem half_congr {f g : E → ℝ} (hf : nativeHalfBound W B f) (h : EqOn f g W) :
    nativeHalfBound W B g := by
  refine ⟨fun x hx => (h hx) ▸ hf.1 x hx, ?_⟩
  intro x hx y hy
  rw [← h hx, ← h hy]
  exact hf.2 x hx y hy

end Bounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Hess" => (E →L[ℝ] E →L[ℝ] ℝ)

private theorem half_hessian {W : Set E} {K : ℝ} {χ : E → ℝ}
    (hk : 0 ≤ K) (hχ : nativeJetBound W K 2 χ) :
    nativeHalfBound W K (fderiv ℝ (fderiv ℝ χ)) := by
  apply half_operator hk
  intro a ha
  apply half_operator hk
  intro b hb
  have h := (hχ.2 b hb).2 a ha
  refine half_congr (f := fun x => fderiv ℝ (fun p => fderiv ℝ χ p b) x a)
    ⟨h.2.1, h.2.2⟩ ?_
  intro x hx
  have hd := ((hχ.1.1.1 x hx).fderiv_right (m := 1) (by simp)).differentiableAt_one
  dsimp only
  rw [fderiv_clm_apply hd (differentiableAt_const b)]
  simp

private theorem half_cross {W : Set E} {K C : ℝ} {χ u : E → ℝ}
    (hk : 0 ≤ K) (hc : 0 ≤ C) (hχ : nativeJetBound W K 2 χ)
    (hu : nativeJetBound W C 1 u) :
    nativeHalfBound W (2 * K * C)
      (fun x => (fderiv ℝ χ x).smulRight (fderiv ℝ u x)) := by
  apply half_operator (by positivity)
  intro a ha
  apply half_operator (by positivity)
  intro b hb
  have h := hχ.1.2 a ha
  have h' := hu.2 b hb
  have h₁ : nativeHalfBound W K (fun x => fderiv ℝ χ x a) := ⟨h.2.1, h.2.2⟩
  have h₂ : nativeHalfBound W C (fun x => fderiv ℝ u x b) := ⟨h'.2.1, h'.2.2⟩
  exact half_mul hk hc h₁ h₂

private theorem cutoff_identity (χ u : E → ℝ) (z : E) (hχ : ContDiffAt ℝ ∞ χ z)
    (hu : ContDiffAt ℝ ∞ u z) (Q : Hess →L[ℝ] ℝ)
    (hQ : ∃ d : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
      Q = nativeFrozenTraceMap d) :
    let P := fun f : E → ℝ => Q (fderiv ℝ (fderiv ℝ f) z)
    let T := Q ((fderiv ℝ χ z).smulRight (fderiv ℝ u z))
    χ z * P u + u z * P χ + (T + T) = P (χ * u) := by
  obtain ⟨d, rfl⟩ := hQ
  have he := native_trace_product E d z χ u hχ hu
  simp [nativeMetricTrace] at he
  simp [nativeFrozenTraceMap]
  linarith only [he]

/-- Estimate the mixed term by applying the same negative trace
to the tensor product of the first derivatives. -/
theorem native_cutoff_trace : nativeCutoffTraceContract := by
  intro E _ _ B K hb hk
  have hb' := zero_le_one.trans hb
  have hk' := zero_le_one.trans hk
  let D := 2 * K + 2 * (2 * B * K) + 2 * (2 * B * (2 * K))
  have hd : 1 ≤ D := by
    unfold D
    exact le_trans hk (by nlinarith [mul_nonneg hb' hk'])
  refine ⟨D, hd, ?_⟩
  intro W Q hq ht χ u C hc hχ hu hf
  have hχ₀ : nativeHalfBound W K χ := ⟨hχ.1.1.2.1, hχ.1.1.2.2⟩
  have hu₀ : nativeHalfBound W C u := ⟨hu.1.2.1, hu.1.2.2⟩
  have h₁ := half_mul hk' hc hχ₀ hf
  have h₂ := half_mul hc (by positivity : 0 ≤ 2 * B * K) hu₀
    (half_apply hb' hk' ht (half_hessian hk' hχ))
  have h₃ := half_apply hb' (by positivity : 0 ≤ 2 * K * C) ht (half_cross hk' hc hχ hu)
  have hh := half_add (half_add h₁ h₂) (half_add h₃ h₃)
  have he : D * C = 2 * K * C + 2 * C * (2 * B * K) +
      (2 * B * (2 * K * C) + 2 * B * (2 * K * C)) := by unfold D; ring
  rw [he]
  exact half_congr hh fun x hx => cutoff_identity χ u x (hχ.1.1.1 x hx) (hu.1.1 x hx)
    (Q x) (hq x hx)

end DifferentialGeometry.PDE.RicciFlow
end
