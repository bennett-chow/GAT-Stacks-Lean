/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGaugeBound

/-! # Endpoint control for the affine background -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Two endpoint inequalities for the background suffice.
No derivative or comparison in time is used for the metric. -/
def nativeDiscPoleIntervalContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P A l φ : E → ℝ) (G h : E →L[ℝ] E →L[ℝ] ℝ) (p : E) (c t b : ℝ),
    t ∈ Icc 0 b →
    (∀ w, c * h w w ≤ nativeDiscLevi P p w + nativeDiscLevi l p w) →
    (∀ w, c * h w w ≤ nativeDiscLevi P p w + b * nativeDiscLevi A p w +
      nativeDiscLevi l p w) →
    (∀ w, G w w = nativeDiscLevi φ p w + nativeDiscLevi P p w +
      t * nativeDiscLevi A p w) →
    ∀ w, c * h w w ≤ G w w - nativeDiscLevi φ p w + nativeDiscLevi l p w

/-- At each vector the slope has a sign. Use the earlier
endpoint for a nonnegative slope and the later one otherwise. -/
theorem native_disc_pole_interval : nativeDiscPoleIntervalContract := by
  intro E _ _ P A l φ G h p c t b ht h₀ hb hg w
  rw [hg w]
  rcases le_total 0 (nativeDiscLevi A p w) with ha | ha
  · linarith only [h₀ w, mul_nonneg ht.1 ha]
  · linarith only [hb w, mul_le_mul_of_nonpos_right ht.2 ha]

end DifferentialGeometry.PDE.RicciFlow
end
