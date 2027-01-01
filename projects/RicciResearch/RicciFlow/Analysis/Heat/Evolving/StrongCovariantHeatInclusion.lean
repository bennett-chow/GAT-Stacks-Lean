/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.StrongCovariantHeatSolution
import RicciFlow.Analysis.Parabolic.TimeL2Inclusion

/-! Strong connection heat solutions descend through the canonical Sobolev inclusions,
with their actual initial data, time evolutions and geometric equations. -/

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

/-- Include both strong representatives into a lower integer Sobolev order. -/
def strongCovariantInclusion (q : SmoothRiemannianMetric I M) (rank : ℕ)
    {n m : ℕ} (hnm : n ≤ m) (T : ℝ)
    (p : timeH1 (TensorHs q 0 rank (m : ℝ)) T × timeL2 (TensorHs q 0 rank ((m + 2 : ℕ) : ℝ)) T) :
    timeH1 (TensorHs q 0 rank (n : ℝ)) T × timeL2 (TensorHs q 0 rank ((n + 2 : ℕ) : ℝ)) T :=
  (timeH1Map (tensorHsInclusion (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ))) p.1,
    timeL2Inclusion (by exact_mod_cast Nat.add_le_add_right hnm 2 :
      ((n + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ)) p.2)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
/-- Sobolev inclusion acts pointwise on the continuous time evolution. -/
theorem strongCovariantInclusion_toFun (q : SmoothRiemannianMetric I M) (rank : ℕ)
    {n m : ℕ} (hnm : n ≤ m) (T : ℝ)
    (p : timeH1 (TensorHs q 0 rank (m : ℝ)) T × timeL2 (TensorHs q 0 rank ((m + 2 : ℕ) : ℝ)) T)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (strongCovariantInclusion q rank hnm T p).1.toFun t =
      tensorHsInclusion (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ)) (p.1.toFun t) :=
  timeH1Map_toFun _ _ ht

/-- The actual connection heat equation and natural initial trace are preserved when
spatial Sobolev regularity is decreased. -/
theorem IsStrongCovariantHeatSolution.inclusion
    {q : SmoothRiemannianMetric I M} {g : ℝ → SmoothRiemannianMetric I M}
    {rank : ℕ} {V : ℝ → TensorRSField (I := I) (M := M) ∞ rank rank}
    {n m : ℕ} {T : ℝ} {u0 : TensorHs q 0 rank ((m + 1 : ℕ) : ℝ)}
    {p : timeH1 (TensorHs q 0 rank (m : ℝ)) T ×
      timeL2 (TensorHs q 0 rank ((m + 2 : ℕ) : ℝ)) T}
    (hp : IsStrongCovariantHeatSolution q g rank V m T u0 p) (hnm : n ≤ m) :
    IsStrongCovariantHeatSolution q g rank V n T
      (tensorHsInclusion (by exact_mod_cast Nat.add_le_add_right hnm 1 :
        ((n + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ)) u0)
      (strongCovariantInclusion q rank hnm T p) := by
  let J0 := tensorHsInclusion (g := q) (r := 0) (s := rank)
    (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ))
  let J2 := tensorHsInclusion (g := q) (r := 0) (s := rank)
    (by exact_mod_cast Nat.add_le_add_right hnm 2 :
      ((n + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ))
  constructor
  · change J0 p.1.initial = _
    rw [hp.initial_trace]
    change tensorHsInclusion _ (tensorHsInclusion _ u0) =
      tensorHsInclusion _ (tensorHsInclusion _ u0)
    rw [← tensorHsInclusion_trans_apply, ← tensorHsInclusion_trans_apply]
  · change timeL2Inclusion _ (timeL2Inclusion _ p.2) =
      timeH1.toTimeL2 _ T (timeH1Map J0 p.1)
    rw [timeH1Map_toTimeL2, ← hp.field_eq]
    change timeL2Inclusion _ (timeL2Inclusion _ p.2) =
      timeL2Inclusion _ (timeL2Inclusion _ p.2)
    rw [timeL2Inclusion_trans_apply, timeL2Inclusion_trans_apply]
  · change (J0.compLpL 2 (timeMeasure T) p.1.deriv : ℝ → _) =ᵐ[timeMeasure T] _
    filter_upwards [J0.coeFn_compLpL (p := 2) (μ := timeMeasure T) p.1.deriv,
      J2.coeFn_compLpL (p := 2) (μ := timeMeasure T) p.2, hp.equation] with t h0 h2 heq
    change _ = covariantHeatHs q (g t) rank n (V t) (J2.compLpL 2 (timeMeasure T) p.2 t)
    rw [h0, h2, heq]
    exact tensorHsInclusion_covariantHeatHs q (g t) rank hnm (V t) (p.2 t)

end RicciFlow.Analysis.Heat
