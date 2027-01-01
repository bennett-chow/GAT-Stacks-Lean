/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.StrongCovariantHeatSolution
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Approximation.Slice

/-! Restriction of a strong geometric connection heat solution, with the actual metric
family translated into the local time coordinate. -/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open RicciFlow.Analysis.Sobolev
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- A slice solves the translated geometric connection heat equation with the natural
Sobolev trace at its left endpoint. -/
theorem IsStrongCovariantHeatSolution.slice
    {q : SmoothRiemannianMetric I M} {g : ℝ → SmoothRiemannianMetric I M}
    {rank : ℕ} {V : ℝ → TensorRSField (I := I) (M := M) ∞ rank rank}
    {n : ℕ} {T c d : ℝ} {u0 w : TensorHs q 0 rank ((n + 1 : ℕ) : ℝ)}
    {p : timeH1 (TensorHs q 0 rank (n : ℝ)) T ×
      timeL2 (TensorHs q 0 rank ((n + 2 : ℕ) : ℝ)) T}
    (hp : IsStrongCovariantHeatSolution q g rank V n T u0 p) (hc : 0 ≤ c) (hdT : d ≤ T)
    (hw : p.1.toFun c = tensorHsInclusion
      (by exact_mod_cast Nat.le_add_right n 1 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ)) w) :
    IsStrongCovariantHeatSolution q (fun t => g (c + t)) rank (fun t => V (c + t)) n (d - c) w
      (p.1.slice c d hc hdT, timeL2.slice p.2 c d hc hdT) := by
  constructor
  · exact hw
  · let J := tensorHsInclusion (g := q) (r := 0) (s := rank)
      (by exact_mod_cast Nat.le_add_right n 2 : (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ))
    change J.compLpL 2 (timeMeasure (d - c)) (timeL2.slice p.2 c d hc hdT) =
      timeH1.toTimeL2 _ (d - c) (p.1.slice c d hc hdT)
    rw [timeH1.toTimeL2_apply, timeH1.slice_toFunL2, ← timeL2.slice_compLpL]
    change timeL2.slice (timeL2Inclusion _ p.2) c d hc hdT = _
    rw [hp.field_eq, timeH1.toTimeL2_apply]
  · filter_upwards [timeH1.slice_deriv p.1 c d hc hdT,
      timeL2.slice_coe p.2 c d hc hdT,
      ae_add_right_timeMeasure hc hdT hp.equation] with t hd hU heq
    rw [hd, hU, add_comm c t]
    exact heq

end RicciFlow.Analysis.Heat
