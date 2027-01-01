/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedCoveredMass

/-! # Positive mass at the sampling time on the actual closed worldline -/
noncomputable section
open Set Filter Metric MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Bamler.Transport
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
open SteadyTranslation
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} (B : PhysicalSourceSlabs R)

/-- Ambient distances of the genuine supported worldlines are exactly original
tensor distances, including at sampling times discarded by a correspondence. -/
theorem physicalPastLabel_dist (j : ℕ) (t : physicalWindow j) (ht : (t : ℝ) < 0) (x y : S.Space) :
    dist (B.physicalPastLabel j t ht x) (B.physicalPastLabel j t ht y) =
      (riemannianEDistOf (R.physicalMetricFamily (B.index j) t) x y).toReal := by
  rw [dist_edist]
  rfl

/-- Lifting an original ball to the supported source keeps its true
distinguished mass. -/
theorem physicalPastLabel_ball_mass (j : ℕ) (t : physicalWindow j) (ht : (t : ℝ) < 0)
    (x : S.Space) (r : ℝ) :
    ((B.supportedPair j).conjugate.probability t).toMeasure
      (ball (B.physicalPastLabel j t ht x) r) =
      ((B.measures j).probability t).toMeasure
        (riemannianBallOf (M := S.Space) (R.physicalMetricFamily (B.index j) t) x r) := by
  let O : (B.flow j).Slice t := x
  let U := ball O r
  have hU : U = riemannianBallOf (M := S.Space) (R.physicalMetricFamily (B.index j) t) x r := by
    ext y
    change dist y O < r ↔ riemannianEDistOf (M := S.Space) _ x y < ENNReal.ofReal r
    rw [dist_comm, ← edist_lt_ofReal]
    rfl
  rw [← hU,← ofConjugateHeatFlowSupport_map_probability (B.measures j) t]
  exact (Measure.map_apply ((B.measures j).restrictSupport_measurableEmbedding t).measurable
    (show MeasurableSet U from isOpen_ball.measurableSet)).symm

private theorem physicalPastLabel_val (j : ℕ) (s : physicalWindow j) (hs : (s : ℝ) < 0)
    (x : S.Space) : (B.physicalPastLabel j s hs x).val = x := rfl

set_option maxHeartbeats 1500000 in
-- The projection of the true supported worldline is the fixed original point.
private theorem half_row_at_physical_label (j : ℕ) (s t : physicalWindow j)
    (hst : s < t) (ht : (t : ℝ) < 0) (x : S.Space) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hsmall : 2 * localKernelLocationConstant 4 1 1 * Real.sqrt ((t : ℝ) - s) ≤ r)
    (hgap : 16 * ((t : ℝ) - s) ≤ ρ ^ 2)
    (hrad : ENNReal.ofReal ρ < curvatureRadius (B.originalSolution j) x t) :
    1 / 2 ≤ ((B.supportedPair j).flow.kernel s t hst.le (B.physicalPastLabel j t ht x)).real
      (ball (B.physicalPastLabel j s (lt_trans hst ht) x) r) :=
  B.half_supported_row_of_original_radius j s t hst _ _
    ((B.physicalPastLabel_val j t ht x).trans
      (B.physicalPastLabel_val j s (lt_trans hst ht) x).symm)
    hr hρ hsmall hgap (by rw [B.physicalPastLabel_val]; exact hrad)

private theorem mass_of_two_supported_balls {J : Set ℝ} {G : MetricFlow.{u} J}
    (ν : G.ConjugateHeatFlow) (s t : J) (hst : s < t) {τ r q A : ℝ}
    (hτ : 0 < τ) (hτgap : τ ≤ (t : ℝ) - s) (a : G.Slice s) (x y : G.Slice t)
    (hrow : 1 / 2 ≤ (G.kernel s t hst.le x).real (ball a r))
    (hbd : dist x y + q ≤ A) (hA : 0 ≤ A) :
    ENNReal.ofReal (gaussianProfile (-(A/Real.sqrt τ))) *
        (ν.probability t).toMeasure (ball y q) ≤ (ν.probability s).toMeasure (ball a r) := by
  apply conjugate_mass_of_bounded_distance ν s t hst hτ hτgap x measurableSet_ball hrow
    measurableSet_ball hA
  intro z hz
  exact (dist_triangle x y z).trans ((add_le_add le_rfl
    ((dist_comm y z).le.trans (mem_ball.mp hz).le)).trans hbd)

set_option maxHeartbeats 1800000 in
-- The two supported slices have different dependent metric structures.
/-- A true later positive ball and a positive original radius at the tested
spatial label give a quantitative earlier positive ball. The later ball may have
any center, including one chosen by a finite covering argument. -/
theorem earlier_mass_of_later_original_ball (j : ℕ) (s t : physicalWindow j)
    (hst : s < t) (ht : (t : ℝ) < 0) (x y : S.Space) {r q ρ τ A m : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) (hτ : 0 < τ) (hτgap : τ ≤ (t : ℝ) - s)
    (hsmall : 2 * localKernelLocationConstant 4 1 1 * Real.sqrt ((t : ℝ) - s) ≤ r)
    (hgap : 16 * ((t : ℝ) - s) ≤ ρ ^ 2)
    (hrad : ENNReal.ofReal ρ < curvatureRadius (B.originalSolution j) x t)
    (hbd : (riemannianEDistOf (R.physicalMetricFamily (B.index j) t) x y).toReal + q ≤ A)
    (hA : 0 ≤ A) (hm : m ≤ ((B.measures j).probability t).toMeasure.real
      (riemannianBallOf (M := S.Space) (R.physicalMetricFamily (B.index j) t) y q)) :
    ENNReal.ofReal (gaussianProfile (-(A/Real.sqrt τ))) * ENNReal.ofReal m ≤
      ((B.measures j).probability s).toMeasure
        (riemannianBallOf (M := S.Space) (R.physicalMetricFamily (B.index j) s) x r) := by
  let x₀ := B.physicalPastLabel j s (lt_trans hst ht) x
  let x₁ := B.physicalPastLabel j t ht x
  let y₁ := B.physicalPastLabel j t ht y
  have hrow := B.half_row_at_physical_label j s t hst ht x hr hρ hsmall hgap hrad
  have hdist : dist x₁ y₁ + q ≤ A := by rw [B.physicalPastLabel_dist]; exact hbd
  have he := mass_of_two_supported_balls (B.supportedPair j).conjugate s t hst hτ hτgap
    x₀ x₁ y₁ hrow hdist hA
  let ν := (B.supportedPair j).conjugate
  have hle : ENNReal.ofReal m ≤ (ν.probability t).toMeasure (ball y₁ q) := by
    rw [B.physicalPastLabel_ball_mass]
    exact (ENNReal.ofReal_le_ofReal hm).trans_eq (ofReal_measureReal (measure_ne_top _ _))
  exact ((mul_le_mul_right hle _).trans he).trans
    (B.physicalPastLabel_ball_mass j s (lt_trans hst ht) x r).le

end BryantBlueprint.PhysicalSourceSlabs
