/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Inputs
import RicciFlow.CheegerJiangNaber.VolumeRatio
import RicciFlow.CheegerJiangNaber.Necks.PackingMeasure
import RicciFlow.CheegerJiangNaber.Strata.Definitions
import RicciFlow.Geometry.Metric.VariableRadiusTube
import Mathlib.Topology.MetricSpace.Thickening

/-! Concrete geometric data in CJN Definition 2.4. Axis witnesses use maps
between the open balls. Our GH-map convention has distortion and density error
at most twice the GH tolerance; the compact GH inequality itself keeps the
printed tolerance. Equivalence of conventions for the full neck predicate is
an explicit correspondence obligation, not a proved theorem here.
-/

noncomputable section
open Set Metric MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Integral.Measure
open scoped ENNReal NNReal Manifold
universe u

namespace CheegerJiangNaber

/-- The dimensional Vitali factor `10^(-10n) ω_n`. -/
def neckTau (n : ℕ) : ℝ≥0 :=
  ((10 : ℝ≥0) ^ (10 * n))⁻¹ *
    ⟨euclideanUnitBallVolume n, (euclideanUnitBallVolume_pos n).le⟩

theorem neckTau_pos (n : ℕ) : 0 < neckTau n := by
  unfold neckTau
  exact mul_pos (inv_pos.mpr (pow_pos (by norm_num) _))
    (euclideanUnitBallVolume_pos n)

variable {X : Type u} [MetricSpace X] [ProperSpace X]

/-- A concrete approximation realizing a symmetry axis. The codomain is the
actual observation ball; the axis is the image of the Euclidean factor. -/
structure SymmetryAxisWitness (k : ℕ) (ε : ℝ) (r : ℝ≥0) (x : X) where
  link : Type u
  metric : MetricSpace link
  compact : @CompactSpace link metric.toUniformSpace.toTopologicalSpace
  close : @Metric.ghDistClosedBalls X (SplitCone k link) inferInstance
    inferInstance inferInstance inferInstance x SplitCone.vertex r < ε * (r : ℝ)
  approximation : ball (SplitCone.vertex : SplitCone k link) (r : ℝ) → ball x (r : ℝ)
  distortion : ∀ a b, |dist (approximation a) (approximation b) - dist a b| ≤ 2 * ε * r
  dense : ∀ y : ball x (r : ℝ), ∃ a, dist (approximation a) y ≤ 2 * ε * r

attribute [instance] SymmetryAxisWitness.metric SymmetryAxisWitness.compact

/-- Image of the model Euclidean axis under the specified GH approximation. -/
def SymmetryAxisWitness.axis {k : ℕ} {ε : ℝ} {r : ℝ≥0} {x : X}
    (w : SymmetryAxisWitness k ε r x) : Set X :=
  (fun a => (w.approximation a : X)) ''
    {a : ball (SplitCone.vertex : SplitCone k w.link) (r : ℝ) |
      (a : SplitCone k w.link).snd = EuclideanCone.vertex}

variable [MeasurableSpace X] [BorelSpace X]

/-- The five geometric neck conditions, with actual normalized Hausdorff volume
ratios and an explicit axis family. A smooth Ricci-limit presentation is attached
separately. All tested scales are positive, including at zero-radius centers.

The centers are closed relative to the observation ball. This local-closure
interpretation includes the full zero-radius cone-axis example; ambient
compactness must not be inferred without an additional hypothesis.

The chosen comparison curvature is explicit. Remark 2.1 uses zero for
nonnegative-Ricci presentations, so it must not always be forced to `-δ²`.
`NeckRegion.ricci` ties this choice to the same actual smooth presentation. -/
structure NeckGeometry (n k : ℕ) (δ : ℝ≥0) (η : ℝ) (p : X) where
  comparisonCurvature : ℝ
  comparison_nonpos : comparisonCurvature ≤ 0
  comparison_lower : -((δ : ℝ) ^ 2) ≤ comparisonCurvature
  centers : Set X
  closed_centers_in_ball : IsClosed ((Subtype.val : ball p 2 → X) ⁻¹' centers)
  centers_subset : centers ⊆ ball p 2
  base_mem : p ∈ centers
  radius : centers → ℝ≥0
  continuous_radius : Continuous radius
  disjoint : Pairwise fun x y : centers =>
    Disjoint (ball (x : X) ((neckTau n : ℝ) ^ 2 * radius x))
      (ball (y : X) ((neckTau n : ℝ) ^ 2 * radius y))
  balls_subset : ∀ x : centers, ball (x : X) ((neckTau n : ℝ) ^ 2 * radius x) ⊆ ball p 2
  pinched : ∀ x : centers, VolumeRatioPinched
    (volumeRatio n comparisonCurvature (x : X) δ⁻¹)
    (volumeRatio n comparisonCurvature (x : X) (δ * radius x)) (δ ^ 2)
  axes : centers → ℝ≥0 → Set X
  symmetric : ∀ (x : centers) (r : ℝ≥0), 0 < r → radius x ≤ r → r ≤ δ⁻¹ →
    ∃ w : SymmetryAxisWitness k ((δ : ℝ) ^ 2) r (x : X), w.axis = axes x r
  not_more_symmetric : ∀ (x : centers) (r : ℝ≥0),
    0 < r → radius x ≤ r → r ≤ δ⁻¹ → ¬ IsQuantitativelySymmetric (k + 1) η r (x : X)
  axis_near_centers : ∀ (x : centers) (r : ℝ≥0),
    0 < r → radius x ≤ r → ball (x : X) (2 * (r : ℝ)) ⊆ ball p 2 →
    axes x r ⊆ thickening ((neckTau n : ℝ) * r) centers
  centers_near_axis : ∀ (x : centers) (r : ℝ≥0),
    0 < r → radius x ≤ r → ball (x : X) (2 * (r : ℝ)) ⊆ ball p 2 →
    centers ∩ ball (x : X) r ⊆ thickening ((neckTau n : ℝ) * r) (axes x r)
  lipschitz_radius : LipschitzWith δ radius

/-- The actual neck set. Openness is proved when the center set is compact;
relative closedness alone is not used as a substitute for that hypothesis. -/
def NeckGeometry.region {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X}
    (N : NeckGeometry n k δ η p) : Set X :=
  ball p 2 \ variableRadiusTube N.centers N.radius

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2
  PointedRiemannianManifold.t2TangentBundle

/-- The source-sequence hypotheses of a small-δ neck, using the same actual
presentation as the normalized limit. The chosen model curvature is a genuine
lower sectional-curvature comparison parameter for Ricci: `Ric ≥ (n-1)K`.
Together with `-δ² ≤ K`, this implies the required stronger small-δ Ricci bound.
Strict noncollapse follows the neck definition. -/
structure NeckRegion (n k : ℕ) (v : ℝ) (δ : ℝ≥0) (η : ℝ) (p : X) where
  geometry : NeckGeometry n k δ η p
  presentation : NoncollapsedRicciLimitPresentation n v X p
  small : 0 < δ ∧ δ ≤ 1
  ricci : ∀ i, RicciBoundedBelow (presentation.manifolds i).metric
    (((n - 1 : ℕ) : ℝ) * geometry.comparisonCurvature)
  noncollapse : ∀ i,
    let P := presentation.manifolds i
    letI : MeasurableSpace P.M := borel P.M
    letI : BorelSpace P.M := ⟨rfl⟩
    v < (riemannianVolumeMeasure (𝓡 n) P.M P.metric).real
      (riemannianBallOf P.metric P.basepoint 1)

end CheegerJiangNaber
