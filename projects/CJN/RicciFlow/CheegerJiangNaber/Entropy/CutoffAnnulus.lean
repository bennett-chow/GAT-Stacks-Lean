/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.Definitions
import DifferentialGeometry.Geometry.Operator.CutoffSupport
import DifferentialGeometry.Geometry.Metric.Distance.Topology

/-! The actual Laplacian of the entropy cutoff is confined to the prescribed
annulus. This localizes the boundary term before applying Gaussian estimates. -/

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I M}
  {p : M} {δ C : ℝ}

omit [T2Space M] [SigmaCompactSpace M] in
/-- The cutoff's joint derivative bound controls its Laplacian alone. -/
theorem EntropyCutoff.abs_laplacian_le (A : EntropyCutoff g p δ C) (y : M) :
    |laplacian (LeviCivita g) g A.value y| ≤ C * δ ^ 2 := by
  have h := A.derivative_bound y
  have hg := metric_inner_self_nonneg g y (gradFun g A.value y)
  linarith

omit [SigmaCompactSpace M] in
/-- The cutoff is constant on the inner ball, hence its actual Laplacian vanishes there. -/
theorem EntropyCutoff.laplacian_eq_zero_inner (A : EntropyCutoff g p δ C)
    {y : M} (hy : y ∈ riemannianBallOf g p δ⁻¹) :
    laplacian (LeviCivita g) g A.value y = 0 := by
  have ho : IsOpen (riemannianBallOf g p δ⁻¹) :=
    isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have he : A.value =ᶠ[𝓝 y] fun _ => 1 := by
    filter_upwards [ho.mem_nhds hy] with z hz
    exact A.equals_one z hz
  exact (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g he).1

omit [SigmaCompactSpace M] in
/-- Outside the closed outer ball the cutoff is locally zero. -/
theorem EntropyCutoff.laplacian_eq_zero_outer (A : EntropyCutoff g p δ C)
    {y : M} (hy : y ∉ riemannianClosedBallOf g p (2 * δ⁻¹)) :
    laplacian (LeviCivita g) g A.value y = 0 := by
  have hc : IsClosed (riemannianClosedBallOf g p (2 * δ⁻¹)) :=
    isClosed_le (continuous_riemannianEDist g p) continuous_const
  have he : A.value =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [hc.isOpen_compl.mem_nhds hy] with z hz
    by_contra hne
    exact hz (show z ∈ riemannianClosedBallOf g p (2 * δ⁻¹) from
      (show riemannianEDistOf g p z < ENNReal.ofReal (2 * δ⁻¹) from A.support_subset hne).le)
  exact (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g he).1

omit [SigmaCompactSpace M] in
/-- A nonzero cutoff Laplacian lies in the closed annulus of radii δ⁻¹ and 2δ⁻¹. -/
theorem EntropyCutoff.laplacian_ne_zero_annulus (A : EntropyCutoff g p δ C)
    {y : M} (hy : laplacian (LeviCivita g) g A.value y ≠ 0) :
    ENNReal.ofReal δ⁻¹ ≤ riemannianEDistOf g p y ∧
      riemannianEDistOf g p y ≤ ENNReal.ofReal (2 * δ⁻¹) := by
  constructor
  · exact not_lt.mp (fun h => hy (A.laplacian_eq_zero_inner h))
  · by_contra h
    exact hy (A.laplacian_eq_zero_outer h)

variable [ConnectedSpace M]

/-- From a center in the half-inner ball, the boundary contribution is at a
uniform positive distance, and is still within the local heat-estimate domain. -/
theorem EntropyCutoff.laplacian_support_distance_bounds (A : EntropyCutoff g p δ C)
    (hδ : 0 < δ) {x y : M} (hx : x ∈ riemannianBallOf g p (δ⁻¹ / 2))
    (hy : laplacian (LeviCivita g) g A.value y ≠ 0) :
    δ⁻¹ / 2 ≤ (riemannianEDistOf g x y).toReal ∧
      (riemannianEDistOf g x y).toReal ≤ 5 / 2 * δ⁻¹ := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  have hp := A.laplacian_ne_zero_annulus hy
  have hpx : dist p x < δ⁻¹ / 2 := by
    change edist p x < ENNReal.ofReal (δ⁻¹ / 2) at hx
    rwa [edist_lt_ofReal] at hx
  have hpy₀ : δ⁻¹ ≤ dist p y := by
    have hh := hp.1
    change ENNReal.ofReal δ⁻¹ ≤ edist p y at hh
    simpa only [edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] using hh
  have hpy₁ : dist p y ≤ 2 * δ⁻¹ := by
    have hh := hp.2
    change edist p y ≤ ENNReal.ofReal (2 * δ⁻¹) at hh
    rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 2 * δ⁻¹)] at hh
  have ht₀ := dist_triangle p x y
  have ht₁ := dist_triangle x p y
  rw [dist_comm x p] at ht₁
  change δ⁻¹ / 2 ≤ (edist x y).toReal ∧ (edist x y).toReal ≤ 5 / 2 * δ⁻¹
  rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  constructor <;> linarith

end CheegerJiangNaber
