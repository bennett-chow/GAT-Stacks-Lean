/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.StrongHodgeSolution
import RicciFlow.Analysis.Heat.Evolving.StrongCovariantHeatInclusion

/-! Strong Hodge solutions descend through the canonical Sobolev inclusions,
with their actual initial data, time evolutions and geometric equations. -/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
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
def strongHodgeInclusion (q : SmoothRiemannianMetric I M) {n m : ℕ} (hnm : n ≤ m) (T : ℝ)
    (p : timeH1 (TensorHs q 0 1 (m : ℝ)) T × timeL2 (TensorHs q 0 1 ((m + 2 : ℕ) : ℝ)) T) :
    timeH1 (TensorHs q 0 1 (n : ℝ)) T × timeL2 (TensorHs q 0 1 ((n + 2 : ℕ) : ℝ)) T :=
  strongCovariantInclusion q 1 hnm T p

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
/-- Sobolev inclusion acts pointwise on the continuous time evolution. -/
theorem strongHodgeInclusion_toFun (q : SmoothRiemannianMetric I M)
    {n m : ℕ} (hnm : n ≤ m) (T : ℝ)
    (p : timeH1 (TensorHs q 0 1 (m : ℝ)) T × timeL2 (TensorHs q 0 1 ((m + 2 : ℕ) : ℝ)) T)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (strongHodgeInclusion q hnm T p).1.toFun t =
      tensorHsInclusion (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ)) (p.1.toFun t) :=
  strongCovariantInclusion_toFun q 1 hnm T p ht

/-- The actual Hodge equation and natural initial trace are preserved when
spatial Sobolev regularity is decreased. -/
theorem IsStrongHodgeSolution.inclusion
    {q : SmoothRiemannianMetric I M} {g : ℝ → SmoothRiemannianMetric I M}
    {n m : ℕ} {T : ℝ} {u0 : TensorHs q 0 1 ((m + 1 : ℕ) : ℝ)}
    {p : timeH1 (TensorHs q 0 1 (m : ℝ)) T ×
      timeL2 (TensorHs q 0 1 ((m + 2 : ℕ) : ℝ)) T}
    (hp : IsStrongHodgeSolution q g m T u0 p) (hnm : n ≤ m) :
    IsStrongHodgeSolution q g n T
      (tensorHsInclusion (by exact_mod_cast Nat.add_le_add_right hnm 1 :
        ((n + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ)) u0)
      (strongHodgeInclusion q hnm T p) := by
  let J0 := tensorHsInclusion (g := q) (r := 0) (s := 1)
    (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ))
  let J2 := tensorHsInclusion (g := q) (r := 0) (s := 1)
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
    change _ = hodgeOneFormHs q (g t) n (J2.compLpL 2 (timeMeasure T) p.2 t)
    rw [h0, h2, heq]
    exact tensorHsInclusion_hodgeOneFormHs q (g t) hnm (p.2 t)

end RicciFlow.Analysis.Heat
