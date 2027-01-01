/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeGramJets

/-! # Real trace of the complex line identity -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Rotation preserves the trace of an arbitrary real bilinear
form in a normalized basis of a Hermitian metric. -/
def nativeLineTraceContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : E →L[ℝ] E →L[ℝ] ℝ) (m : ℕ) (d : Module.Basis (Fin m) ℝ E)
    (A : Matrix (Fin m) (Fin m) ℝ) (u : E → ℝ) (z : E),
    (∀ a b, g a b = g b a) → (∀ a b, g (Complex.I • a) (Complex.I • b) = g a b) →
    Matrix.of (fun i j => g (d i) (d j)) = 1 →
    (∀ i, A i i = (fderiv ℝ (fderiv ℝ u) z (d i) (d i) +
      fderiv ℝ (fderiv ℝ u) z (Complex.I • d i) (Complex.I • d i)) / 2) →
    nativeMetricTrace d z u = -(2 * (A.trace / 2))

open private trace_rotation from RicciFlow.Geometry.Flow.RicciFlow.NativeKahlerTrace

/-- Sum the two diagonal evaluations before cancelling the
normalization of the complex trace with the real factor two. -/
theorem native_line_trace : nativeLineTraceContract := by
  intro E _ _ g m d A u z hs hj hd h
  have ht := Finset.sum_congr (show (Finset.univ : Finset (Fin m)) = _ from rfl)
    (fun i _ => h i)
  rw [← Finset.sum_div, Finset.sum_add_distrib, trace_rotation g d hd hs hj] at ht
  unfold nativeMetricTrace
  change _ = -(2 * ((∑ i, A i i) / 2))
  rw [ht]
  ring

end DifferentialGeometry.PDE.RicciFlow
end
