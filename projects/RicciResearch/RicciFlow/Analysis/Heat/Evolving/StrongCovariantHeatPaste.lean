/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.StrongCovariantHeatSolution
import RicciFlow.Analysis.Parabolic.TimeH1Paste

/-! Adjacent strong solutions of the geometric connection heat equation concatenate
when their traces agree. The second solution uses the shifted metric family. -/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open RicciFlow.Analysis.Sobolev RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- Matching strong connection heat solutions on adjacent intervals give a strong
solution on their union, with the original initial datum and metric family. -/
theorem IsStrongCovariantHeatSolution.paste
    {q : SmoothRiemannianMetric I M} {g : ℝ → SmoothRiemannianMetric I M}
    {rank : ℕ} {V : ℝ → TensorRSField (I := I) (M := M) ∞ rank rank}
    {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {u0 u1 : TensorHs q 0 rank ((n + 1 : ℕ) : ℝ)}
    {p : timeH1 (TensorHs q 0 rank (n : ℝ)) a ×
      timeL2 (TensorHs q 0 rank ((n + 2 : ℕ) : ℝ)) a}
    {r : timeH1 (TensorHs q 0 rank (n : ℝ)) b ×
      timeL2 (TensorHs q 0 rank ((n + 2 : ℕ) : ℝ)) b}
    (hp : IsStrongCovariantHeatSolution q g rank V n a u0 p)
    (hr : IsStrongCovariantHeatSolution q (fun t => g (a + t)) rank (fun t => V (a + t)) n b u1 r)
    (hjoin : r.1.initial = p.1.toFun a) :
    IsStrongCovariantHeatSolution q g rank V n (a + b) u0
      (timeH1Paste ha hb p.1 r.1, timeL2Paste ha hb p.2 r.2) := by
  constructor
  · rw [timeH1Paste_initial]
    exact hp.initial_trace
  · let J := tensorHsInclusion (g := q) (r := 0) (s := rank)
      (by exact_mod_cast Nat.le_add_right n 2 : (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ))
    change J.compLpL 2 (timeMeasure (a + b)) (timeL2Paste ha hb p.2 r.2) =
      timeH1.toTimeL2 _ (a + b) (timeH1Paste ha hb p.1 r.1)
    rw [timeH1Paste_toTimeL2 ha hb p.1 r.1 hjoin, ← timeL2Paste_compLpL]
    change timeL2Paste ha hb (timeL2Inclusion _ p.2) (timeL2Inclusion _ r.2) = _
    rw [hp.field_eq, hr.field_eq]
  · change ((timeH1Paste ha hb p.1 r.1).deriv : ℝ → _) =ᵐ[timeMeasure (a + b)] _
    rw [timeH1Paste_deriv]
    apply ae_timeMeasure_add ha hb
    · filter_upwards [timeL2Paste_left ha hb p.1.deriv r.1.deriv,
        timeL2Paste_left ha hb p.2 r.2, hp.equation] with t hd hU heq
      rw [hd, hU, heq]
    · filter_upwards [timeL2Paste_right_shift ha hb p.1.deriv r.1.deriv,
        timeL2Paste_right_shift ha hb p.2 r.2, hr.equation] with t hd hU heq
      rw [hd, hU]
      exact heq

end RicciFlow.Analysis.Heat
