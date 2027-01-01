/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.RiemannianHausdorff
import RicciFlow.Geometry.Manifold.RegularBoundary
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance

/-!
# Local almost-Euclidean isoperimetry

The source class consists of open connected C1 regular domains contained in the
specified region. At the pseudolocality endpoint this region is a finite-radius
ball in a complete manifold, so these domains are bounded. The measure is the
actual metric volume; area is normalized Hausdorff measure of the actual frontier.
A separate internal class uses relatively compact smooth connected tests.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open RicciFlow.Analysis.Integration.Measure RicciFlow.Geometry.Manifold
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Geometry.Comparison.Isoperimetry

/-- The sharp Euclidean constant n^n times the volume of the Euclidean unit ball. -/
def euclideanConstant (n : ℕ) : ℝ≥0∞ :=
  (n : ℝ≥0∞) ^ n * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The exact area-volume inequality for a test set. Extended nonnegative values
avoid the totalization of infinite area or volume to zero. -/
def IsoperimetricInequality (g : SmoothRiemannianMetric I M) (δ : ℝ) (Ω : Set M) : Prop :=
  ENNReal.ofReal (1 - δ) * euclideanConstant (Module.finrank ℝ E) *
    (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M g Ω) ^
      (Module.finrank ℝ E - 1) ≤ boundaryArea g Ω ^ Module.finrank ℝ E

/-- The source C1 regular-domain hypothesis on the given region. -/
def AlmostEuclideanOn (g : SmoothRiemannianMetric I M) (δ : ℝ) (U : Set M) : Prop :=
  ∀ Ω : Set M, IsOpen Ω → IsPreconnected Ω → HasRegularBoundary I 1 Ω →
    Ω ⊆ U → IsoperimetricInequality g δ Ω

/-- The connected smooth test class used before the finite-component adapter. -/
def SmoothTestIsoperimetryOn (g : SmoothRiemannianMetric I M) (δ : ℝ) (U : Set M) : Prop :=
  ∀ Ω : Set M, IsOpen Ω → IsPreconnected Ω → HasRegularBoundary I ∞ Ω →
    IsCompact (closure Ω) → closure Ω ⊆ U → IsoperimetricInequality g δ Ω

/-- C1 source isoperimetry applies to smooth tests by inclusion, without an
approximation or an unproved equivalence of domain classes. -/
theorem AlmostEuclideanOn.smoothTestIsoperimetryOn {g : SmoothRiemannianMetric I M}
    {δ : ℝ} {U : Set M} (h : AlmostEuclideanOn g δ U) :
    SmoothTestIsoperimetryOn g δ U := by
  intro Ω hΩ hc hb _ hU
  exact h Ω hΩ hc hb.contDiff_one (Subset.trans subset_closure hU)

/-- Restricting the initial region preserves the same defect and metric. -/
theorem AlmostEuclideanOn.mono {g : SmoothRiemannianMetric I M}
    {δ : ℝ} {U V : Set M} (h : AlmostEuclideanOn g δ U) (hVU : V ⊆ U) :
    AlmostEuclideanOn g δ V :=
  fun Ω hΩ hc hb hΩV => h Ω hΩ hc hb (hΩV.trans hVU)

end RicciFlow.Geometry.Comparison.Isoperimetry
