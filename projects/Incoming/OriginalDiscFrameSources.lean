/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscFrame
import OriginalDiscJacobianSources

/-! # Trace comparison on the actual moving vectors -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- For a central real orthonormal frame the logarithm is the
log determinant ratio. The pullback in the trace can lose rank. -/
def nativeDiscTraceContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (G : ℂ → E →L[ℝ] E →L[ℝ] ℝ),
    ContinuousOn G (closedBall 0 1) →
    (∀ z ∈ closedBall (0 : ℂ) 1, (∀ x y, G z x y = G z y x) ∧
      (∀ x, x ≠ 0 → 0 < G z x x)) →
    ∀ (v : E) (α : E →L[ℂ] ℂ),
    let J := fun (z : ℂ) (w : E) => w - (z * α w) • v
    let H := fun z => Matrix.of (fun i j => G z (e i) (e j))
    0 ≤ nativeDiscMean (fun z =>
      (∑ i, G z (J z (e i)) (J z (e i))) - Module.finrank ℝ E - Real.log (H z).det)

/-- The trace is taken along the same transformed vectors
used to compute the determinant. -/
theorem native_disc_trace : nativeDiscTraceContract := by
  intro E _ _ _ e G hc hp v α J H
  let B := fun z : ℂ => Matrix.of (fun i j => G z (J z (e i)) (J z (e j)))
  have hr (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) :=
    native_disc_frame e (G z) (hp z hz).1 (hp z hz).2 v α z
  have hh : ContinuousOn H (closedBall 0 1) := by
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    exact (hc.clm_apply continuousOn_const).clm_apply continuousOn_const
  have hj (w : E) : Continuous (fun z => J z w) := by
    unfold J
    fun_prop
  have hb : ContinuousOn B (closedBall 0 1) := by
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    exact (hc.clm_apply (hj (e i)).continuousOn).clm_apply (hj (e j)).continuousOn
  have hd : ContinuousOn (fun z => Real.log (H z).det) (closedBall 0 1) :=
    (continuous_id.matrix_det.comp_continuousOn hh).log (fun z hz => (hr z hz).1.det_pos.ne')
  have h := native_disc_determinant (α v) _ B hd hb (by
    intro z hz
    rw [Real.exp_log (hr z hz).1.det_pos]
    exact (hr z hz).2)
  simpa only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, B, Fintype.card_fin] using h

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_trace))

end DifferentialGeometry.PDE.RicciFlow
end
