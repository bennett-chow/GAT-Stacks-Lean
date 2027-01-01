/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscShiftedClock

/-! # Positivity at a restart and semipositivity through pullback -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Restrict one affine background to the positive restart.
The terminal form may vanish, and the map from the model
to the ambient chart may have any rank. -/
def nativeDiscAffineRestartContract : Prop :=
  ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (P Q : F → ℝ) (ψ : E → F)
    (z : E) (s T : ℝ), 0 ≤ s → s < T → ContDiffAt ℂ 2 ψ z →
    ContDiffAt ℝ 2 P (ψ z) → ContDiffAt ℝ 2 Q (ψ z) →
    (∀ w, 0 ≤ nativeDiscLevi P (ψ z) w + T * nativeDiscLevi Q (ψ z) w) →
    let B := fun y => P y + s * Q y
    ContDiffAt ℝ 2 B (ψ z) ∧ ContDiffAt ℝ 2 (B ∘ ψ) z ∧ ContDiffAt ℝ 2 (Q ∘ ψ) z ∧
    (∀ w, nativeDiscLevi (B ∘ ψ) z w =
      nativeDiscLevi (P ∘ ψ) z w + s * nativeDiscLevi (Q ∘ ψ) z w) ∧
    (∀ w, 0 ≤ nativeDiscLevi (B ∘ ψ) z w + (T - s) * nativeDiscLevi (Q ∘ ψ) z w) ∧
    (∀ w, 0 < nativeDiscLevi P (ψ z) w → 0 < nativeDiscLevi B (ψ z) w)

/-- The terminal contribution has nonnegative sign. For
strict positivity keep the fraction of the initial form
in the original ambient direction before pulling back. -/
theorem native_disc_affine_restart : nativeDiscAffineRestartContract := by
  intro E F _ _ _ _ P Q ψ z s T hs hT hψ hP hQ ht B
  have hb : ContDiffAt ℝ 2 B (ψ z) := hP.add (contDiffAt_const.mul hQ)
  have he (u) : nativeDiscLevi B (ψ z) u =
      nativeDiscLevi P (ψ z) u + s * nativeDiscLevi Q (ψ z) u := by
    have h0 : (fun y => P y + s * Q y + 0) = B := by ext; simp [B]
    rw [← h0]
    exact (native_disc_affine_levi P Q _ s 0 hP hQ).2 u
  obtain ⟨hc, hd⟩ := native_disc_pullback ψ B z hψ hb
  obtain ⟨hq, hq'⟩ := native_disc_pullback ψ Q z hψ hQ
  refine ⟨hb, hc, hq, ?_, ?_, ?_⟩
  · intro w
    rw [hd, he, hq', (native_disc_pullback ψ P z hψ hP).2]
  · intro w
    rw [hd, he, hq']
    linarith only [ht (fderiv ℂ ψ z w)]
  intro w hw
  rw [he]
  have hpos := mul_pos (sub_pos.mpr hT) hw
  have hnon := mul_nonneg hs (ht w)
  apply pos_of_mul_pos_right _ (hs.trans hT.le)
  linarith only [hpos, hnon]

end DifferentialGeometry.PDE.RicciFlow
end
