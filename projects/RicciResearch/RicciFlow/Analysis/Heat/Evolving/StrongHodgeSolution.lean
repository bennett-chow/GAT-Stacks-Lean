/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.HodgeMetricChange
import RicciFlow.Analysis.Heat.Evolving.StrongCovariantHeatSolution
import RicciFlow.Analysis.Parabolic.TimeH1Map
import DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.Interpolation.TimeL2Limit

/-!
# Strong solutions of the geometric Hodge equation

The solution predicate records the actual initial trace, the relation between
the time evolution and the spatial field, and the geometric Hodge PDE. Its
truth is preserved by canonical change of reference metric.
-/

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

/-- A strong solution of the actual geometric Hodge equation, measured on
the fixed reference metric `q`. Both representatives describe the same field. -/
structure IsStrongHodgeSolution (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) (n : ℕ) (T : ℝ)
    (u0 : TensorHs q 0 1 ((n + 1 : ℕ) : ℝ))
    (p : timeH1 (TensorHs q 0 1 (n : ℝ)) T ×
      timeL2 (TensorHs q 0 1 ((n + 2 : ℕ) : ℝ)) T) : Prop where
  initial_trace : p.1.initial =
    tensorHsInclusion (by exact_mod_cast Nat.le_add_right n 1 :
      (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ)) u0
  field_eq : timeL2Inclusion (by exact_mod_cast Nat.le_add_right n 2 :
    (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ)) p.2 = timeH1.toTimeL2 _ T p.1
  equation : (p.1.deriv : ℝ → TensorHs q 0 1 (n : ℝ)) =ᵐ[timeMeasure T]
    fun r => hodgeOneFormHs q (g r) n (p.2 r)

/-- Canonically change the reference metric in both strong representatives. -/
def strongHodgeMetricChange (q q' : SmoothRiemannianMetric I M) (n : ℕ) (T : ℝ)
    (p : timeH1 (TensorHs q 0 1 (n : ℝ)) T ×
      timeL2 (TensorHs q 0 1 ((n + 2 : ℕ) : ℝ)) T) :
    timeH1 (TensorHs q' 0 1 (n : ℝ)) T ×
      timeL2 (TensorHs q' 0 1 ((n + 2 : ℕ) : ℝ)) T :=
  strongCovariantMetricChange q q' 1 n T p

/-- The pointwise time evolution is unchanged geometrically by reference change. -/
theorem strongHodgeMetricChange_toFun (q q' : SmoothRiemannianMetric I M)
    (n : ℕ) (T : ℝ) (p : timeH1 (TensorHs q 0 1 (n : ℝ)) T ×
      timeL2 (TensorHs q 0 1 ((n + 2 : ℕ) : ℝ)) T)
    {r : ℝ} (hr : r ∈ Icc 0 T) :
    (strongHodgeMetricChange q q' n T p).1.toFun r =
      covariantHsMetricEquiv q q' 1 n (p.1.toFun r) :=
  strongCovariantMetricChange_toFun q q' 1 n T p hr

/-- The complete geometric PDE, initial datum, and representative relation
are preserved by reference-metric change. -/
theorem IsStrongHodgeSolution.changeReference
    {q : SmoothRiemannianMetric I M} {g : ℝ → SmoothRiemannianMetric I M}
    {n : ℕ} {T : ℝ} {u0 : TensorHs q 0 1 ((n + 1 : ℕ) : ℝ)}
    {p : timeH1 (TensorHs q 0 1 (n : ℝ)) T ×
      timeL2 (TensorHs q 0 1 ((n + 2 : ℕ) : ℝ)) T}
    (hp : IsStrongHodgeSolution q g n T u0 p) (q' : SmoothRiemannianMetric I M) :
    IsStrongHodgeSolution q' g n T
      (covariantHsMetricEquiv q q' 1 (n + 1) u0) (strongHodgeMetricChange q q' n T p) := by
  let J0 := (covariantHsMetricEquiv q q' 1 n).toContinuousLinearMap
  let J2 := (covariantHsMetricEquiv q q' 1 (n + 2)).toContinuousLinearMap
  let Iq := tensorHsInclusion (g := q) (r := 0) (s := 1)
    (by exact_mod_cast Nat.le_add_right n 2 : (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ))
  let Ig := tensorHsInclusion (g := q') (r := 0) (s := 1)
    (by exact_mod_cast Nat.le_add_right n 2 : (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ))
  constructor
  · change J0 p.1.initial = _
    rw [hp.initial_trace]
    exact covariantHsMetricEquiv_inclusion q q' 1 (Nat.le_add_right n 1) u0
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
    exact (covariantHsMetricEquiv_inclusion q q' 1 (Nat.le_add_right n 2) (p.2 r)).symm
  · change (J0.compLpL 2 (timeMeasure T) p.1.deriv : ℝ → _) =ᵐ[timeMeasure T] _
    filter_upwards [J0.coeFn_compLpL (p := 2) (μ := timeMeasure T) p.1.deriv,
      J2.coeFn_compLpL (p := 2) (μ := timeMeasure T) p.2, hp.equation] with r h0 h2 heq
    change _ = hodgeOneFormHs q' (g r) n (J2.compLpL 2 (timeMeasure T) p.2 r)
    rw [h0, h2, heq]
    exact covariantHsMetricEquiv_hodgeOneFormHs q q' (g r) n (p.2 r)

end RicciFlow.Analysis.Heat
