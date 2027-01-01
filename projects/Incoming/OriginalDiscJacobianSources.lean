/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscJacobian
import OriginalChartPowerSources

/-! # Disc log determinant comparison in real frames -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Normalized planar area written as iterated real integrals. -/
def nativeDiscMean (f : ℂ → ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..1, 2 * r * Real.circleAverage f 0 r

/-- In a frame normalized at the center, L is the logarithm of
the real Gram determinant of the displaced metric. B is its
pullback by the moving rank-one variation. -/
def nativeDiscDeterminantContract : Prop :=
  ∀ {m : ℕ} (a : ℂ) (L : ℂ → ℝ) (B : ℂ → Matrix (Fin m) (Fin m) ℝ),
    ContinuousOn L (closedBall 0 1) → ContinuousOn B (closedBall 0 1) →
    (∀ z ∈ closedBall (0 : ℂ) 1, (B z).PosSemidef ∧
      (B z).det = ‖1 - z * a‖ ^ 4 * Real.exp (L z)) →
    0 ≤ nativeDiscMean (fun z => (B z).trace - m - L z)

private theorem det_trace_exp {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (hb : B.PosSemidef) : B.det ≤ Real.exp (B.trace - m) := by
  let f := hb.isHermitian.eigenvalues
  have he : ∑ i, (f i - 1) = B.trace - m := by
    rw [hb.isHermitian.trace_eq_sum_eigenvalues, Finset.sum_sub_distrib]
    simp [f]
  rw [← he, Real.exp_sum, hb.isHermitian.det_eq_prod_eigenvalues]
  apply Finset.prod_le_prod₀
  · intro i _
    simpa using hb.eigenvalues_nonneg i
  · intro i _
    have h : f i ≤ Real.exp (f i - 1) := by
      linarith only [Real.add_one_le_exp (f i - 1)]
    simpa [f] using h

/-- The Jacobian estimate applies with no lower eigenvalue
bound for the pulled matrix. Average with the same radial
weight as the potential test. -/
theorem native_disc_determinant : nativeDiscDeterminantContract := by
  intro m a L B hl hb h
  have ht : ContinuousOn (fun z => (B z).trace - m - L z) (closedBall 0 1) :=
    ((continuous_id.matrix_trace.comp_continuousOn hb).sub continuousOn_const).sub hl
  apply intervalIntegral.integral_nonneg zero_le_one
  intro r hr
  have hs : sphere (0 : ℂ) |r| ⊆ closedBall 0 1 :=
    sphere_subset_closedBall.trans (closedBall_subset_closedBall (by
      rw [abs_of_nonneg hr.1]
      exact hr.2))
  refine mul_nonneg (mul_nonneg (by norm_num) hr.1) (native_disc_jacobian a r _
    (ht.mono hs).circleIntegrable' ?_)
  intro z hz
  obtain ⟨hp, he⟩ := h z (hs hz)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), ← he]
  exact det_trace_exp _ hp

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_determinant))

end DifferentialGeometry.PDE.RicciFlow
end
