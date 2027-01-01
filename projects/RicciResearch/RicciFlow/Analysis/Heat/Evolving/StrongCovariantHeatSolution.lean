/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CovariantHeatOperator
import RicciFlow.Analysis.Parabolic.TimeH1Map
import DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.Interpolation.TimeL2Limit

/-! Strong solutions of connection heat with a smooth bundle potential.
The actual initial trace, field representatives and geometric equation
are preserved by canonical change of the Sobolev reference metric. -/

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

/-- A strong solution of the actual geometric connection heat equation, measured on
the fixed reference metric `q`. Both representatives describe the same field. -/
structure IsStrongCovariantHeatSolution (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) (k : ℕ)
    (V : ℝ → TensorRSField (I := I) (M := M) ∞ k k) (n : ℕ) (T : ℝ)
    (u0 : TensorHs q 0 k ((n + 1 : ℕ) : ℝ))
    (p : timeH1 (TensorHs q 0 k (n : ℝ)) T ×
      timeL2 (TensorHs q 0 k ((n + 2 : ℕ) : ℝ)) T) : Prop where
  initial_trace : p.1.initial =
    tensorHsInclusion (by exact_mod_cast Nat.le_add_right n 1 :
      (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ)) u0
  field_eq : timeL2Inclusion (by exact_mod_cast Nat.le_add_right n 2 :
    (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ)) p.2 = timeH1.toTimeL2 _ T p.1
  equation : (p.1.deriv : ℝ → TensorHs q 0 k (n : ℝ)) =ᵐ[timeMeasure T]
    fun r => covariantHeatHs q (g r) k n (V r) (p.2 r)

/-- Canonically change the reference metric in both strong representatives. -/
def strongCovariantMetricChange (q q' : SmoothRiemannianMetric I M) (k n : ℕ) (T : ℝ)
    (p : timeH1 (TensorHs q 0 k (n : ℝ)) T ×
      timeL2 (TensorHs q 0 k ((n + 2 : ℕ) : ℝ)) T) :
    timeH1 (TensorHs q' 0 k (n : ℝ)) T ×
      timeL2 (TensorHs q' 0 k ((n + 2 : ℕ) : ℝ)) T :=
  (timeH1Map (covariantHsMetricEquiv q q' k n).toContinuousLinearMap p.1,
    (covariantHsMetricEquiv q q' k (n + 2)).toContinuousLinearMap.compLpL
      2 (timeMeasure T) p.2)

/-- The pointwise time evolution is unchanged geometrically by reference change. -/
theorem strongCovariantMetricChange_toFun (q q' : SmoothRiemannianMetric I M)
    (k n : ℕ) (T : ℝ) (p : timeH1 (TensorHs q 0 k (n : ℝ)) T ×
      timeL2 (TensorHs q 0 k ((n + 2 : ℕ) : ℝ)) T)
    {r : ℝ} (hr : r ∈ Icc 0 T) :
    (strongCovariantMetricChange q q' k n T p).1.toFun r =
      covariantHsMetricEquiv q q' k n (p.1.toFun r) :=
  timeH1Map_toFun _ _ hr

/-- The complete geometric PDE, initial datum, and representative relation
are preserved by reference-metric change. -/
theorem IsStrongCovariantHeatSolution.changeReference
    {q : SmoothRiemannianMetric I M} {g : ℝ → SmoothRiemannianMetric I M}
    {k : ℕ} {V : ℝ → TensorRSField (I := I) (M := M) ∞ k k}
    {n : ℕ} {T : ℝ} {u0 : TensorHs q 0 k ((n + 1 : ℕ) : ℝ)}
    {p : timeH1 (TensorHs q 0 k (n : ℝ)) T ×
      timeL2 (TensorHs q 0 k ((n + 2 : ℕ) : ℝ)) T}
    (hp : IsStrongCovariantHeatSolution q g k V n T u0 p) (q' : SmoothRiemannianMetric I M) :
    IsStrongCovariantHeatSolution q' g k V n T
      (covariantHsMetricEquiv q q' k (n + 1) u0) (strongCovariantMetricChange q q' k n T p) := by
  let J0 := (covariantHsMetricEquiv q q' k n).toContinuousLinearMap
  let J2 := (covariantHsMetricEquiv q q' k (n + 2)).toContinuousLinearMap
  let Iq := tensorHsInclusion (g := q) (r := 0) (s := k)
    (by exact_mod_cast Nat.le_add_right n 2 : (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ))
  let Ig := tensorHsInclusion (g := q') (r := 0) (s := k)
    (by exact_mod_cast Nat.le_add_right n 2 : (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ))
  constructor
  · change J0 p.1.initial = _
    rw [hp.initial_trace]
    exact covariantHsMetricEquiv_inclusion q q' k (Nat.le_add_right n 1) u0
  · change Ig.compLpL 2 (timeMeasure T) (J2.compLpL 2 (timeMeasure T) p.2) =
      timeH1.toTimeL2 _ T (timeH1Map J0 p.1)
    rw [timeH1Map_toTimeL2]
    apply Lp.ext
    have hq := Iq.coeFn_compLpL (p := 2) (μ := timeMeasure T) p.2
    change timeL2Inclusion _ p.2 =ᵐ[timeMeasure T] _ at hq
    rw [hp.field_eq] at hq
    filter_upwards [Ig.coeFn_compLpL (p := 2) (μ := timeMeasure T)
        (J2.compLpL 2 (timeMeasure T) p.2),
      J2.coeFn_compLpL (p := 2) (μ := timeMeasure T) p.2,
      J0.coeFn_compLpL (p := 2) (μ := timeMeasure T) (timeH1.toTimeL2 _ T p.1), hq]
      with r hI hJ h0 hq
    rw [hI, hJ, h0, hq]
    exact (covariantHsMetricEquiv_inclusion q q' k (Nat.le_add_right n 2) (p.2 r)).symm
  · change (J0.compLpL 2 (timeMeasure T) p.1.deriv : ℝ → _) =ᵐ[timeMeasure T] _
    filter_upwards [J0.coeFn_compLpL (p := 2) (μ := timeMeasure T) p.1.deriv,
      J2.coeFn_compLpL (p := 2) (μ := timeMeasure T) p.2, hp.equation] with r h0 h2 heq
    change _ = covariantHeatHs q' (g r) k n (V r) (J2.compLpL 2 (timeMeasure T) p.2 r)
    rw [h0, h2, heq]
    exact covariantHsMetricEquiv_covariantHeatHs q q' (g r) k n (V r) (p.2 r)

end RicciFlow.Analysis.Heat
