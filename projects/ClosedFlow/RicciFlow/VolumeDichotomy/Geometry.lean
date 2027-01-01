/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.Analysis
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Normalized
import DifferentialGeometry.Geometry.Metric.Completeness
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Basic

/-! # Canonical geometry and open volume-dichotomy interface

Source: `VolumeDichotomy02.tex`, Theorem `thm:main`, Proposition `prop:radius`.
All balls, scalar curvature, soliton equation and volumes below are canonical
objects from the pinned DifferentialGeometry library. Classical singularity-model
convergence is NOT represented by an arbitrary proposition: that geometric input
has no interface in this skeleton and must still be integrated.
-/

noncomputable section
open Set MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual normalized four-dimensional shrinker data. This does not encode the
extra classical singularity-model hypothesis of the manuscript. -/
structure FourDimensionalShrinker (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) : Prop where
  dimension : Module.finrank ℝ E = 4
  connected : ConnectedSpace M
  noncompact : ¬ IsCompact (univ : Set M)
  normalized : normalizedGradientRicciSoliton g f

/-- Unnormalized r⁻⁴ volume limit; positivity agrees with the manuscript.
The limit is an actual finite real number, with an explicit positivity witness. -/
def PositiveVolumeRatio (g : SmoothRiemannianMetric I M) (o : M) : Prop :=
  (∀ r : ℝ, riemannianVolumeMeasure I M g (riemannianBallOf g o r) ≠ ⊤) ∧
  ∃ a : ℝ, 0 < a ∧ Tendsto
    (fun r : ℝ => (riemannianVolumeMeasure I M g (riemannianBallOf g o r)).toReal / r^4)
    atTop (𝓝 a)

/-- ENNReal volume inequality prevents infinite-volume balls from becoming zero
through `toReal`. The constant must be strictly positive. -/
def AtMostQuadraticVolume (g : SmoothRiemannianMetric I M) (o : M) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
    riemannianVolumeMeasure I M g (riemannianBallOf g o r) ≤ ENNReal.ofReal (C * r^2)

/-- The full all-basepoint conclusion, as a specification only. -/
def VolumeDichotomyConclusion (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ o : M, PositiveVolumeRatio g o ∨ AtMostQuadraticVolume g o

/-- Scalar signs that the zero-volume-ratio branch must produce. The lower
bound is strictly positive and uniform over M. No such producer is proved here. -/
structure ScalarSignStage (g : SmoothRiemannianMetric I M) : Prop where
  nonnegative : ∀ x, 0 ≤ metricScalarAt g x
  positive_lower_bound : ∃ m : ℝ, 0 < m ∧ ∀ x, m ≤ metricScalarAt g x

omit [NeZero (Module.finrank ℝ E)] in
/-- A small genuine consequence of the canonical normalization. -/
theorem scalar_le_potential (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (h : FourDimensionalShrinker g f) (x : M) :
    metricScalarAt g x ≤ f x := by
  have hn := normGradSqFun_nonneg g (f : M → ℝ) x
  have he := h.normalized.2.2 x
  linarith

omit [NeZero (Module.finrank ℝ E)] in
theorem potential_nonnegative (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (h : FourDimensionalShrinker g f)
    (hs : ScalarSignStage g) (x : M) : 0 ≤ f x :=
  (hs.nonnegative x).trans (scalar_le_potential g f h x)

/-- The two geometric/analytic interfaces required for the final volume step.
The potential estimate gives `ball_sublevel`; the weighted ODE argument gives
`sublevel_linear`. Both are open producers, not claims of solved geometry. -/
structure PotentialVolumeStage (g : SmoothRiemannianMetric I M) (f : M → ℝ) where
  C : ℝ
  C_pos : 0 < C
  sublevel_linear : ∀ T : ℝ, 1 ≤ T →
    riemannianVolumeMeasure I M g {x | f x ≤ T} ≤ ENNReal.ofReal (C * T)
  ball_sublevel : ∀ o : M, ∃ A : ℝ, 1 ≤ A ∧ ∀ r : ℝ, 1 ≤ r →
    riemannianBallOf g o r ⊆ {x | f x ≤ A * r^2}

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- Conditional assembly with genuine Riemannian ball volumes at every center.
There is no assumption containing the quadratic conclusion itself. -/
theorem quadratic_of_potential_volume_stage (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (h : PotentialVolumeStage g f) :
    ∀ o : M, AtMostQuadraticVolume g o := by
  intro o
  obtain ⟨A, hA, hball⟩ := h.ball_sublevel o
  refine ⟨h.C * A, mul_pos h.C_pos (by linarith), ?_⟩
  intro r hr
  have hr2 : 1 ≤ r^2 := by nlinarith
  have hT : 1 ≤ A * r^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hr2)]
  calc
    riemannianVolumeMeasure I M g (riemannianBallOf g o r) ≤
        riemannianVolumeMeasure I M g {x | f x ≤ A * r^2} := measure_mono (hball r hr)
    _ ≤ ENNReal.ofReal (h.C * (A * r^2)) := h.sublevel_linear _ hT
    _ = ENNReal.ofReal (h.C * A * r^2) := by rw [mul_assoc]

end RicciFlow.VolumeDichotomy
