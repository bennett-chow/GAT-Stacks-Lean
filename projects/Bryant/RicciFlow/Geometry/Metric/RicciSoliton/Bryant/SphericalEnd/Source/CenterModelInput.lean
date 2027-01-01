/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CenterLocalization
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedCollarEscape

/-!
# The smooth spherical-end theorem from center-only spatial convergence

A single family of locally overlapping concentration balls, with smooth cylindrical
limits marked at the centers on every diverging sequence of times, suffices.
The radii use the unnormalized intrinsic soliton metric. Neither positive scalar
curvature, a lower bound for the potential nor a description of the ends is assumed.
-/

open Bundle Set Filter Manifold Function Metric
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle BryantLaw
noncomputable section
namespace BryantBlueprint
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- Marked, smooth whole-cylinder limits along center sequences and eventual local
overlap of center balls, expressed using the original intrinsic distance. -/
structure OverlappingMarkedCenterLimits (g : SmoothRiemannianMetric I₄ M) where
  center : ℝ → M
  scale : ℝ → ℝ
  linkScale : ℝ
  convergence : MarkedCenterLimits g center scale linkScale
  continuous_scale : Continuous scale
  overlap : ∃ a : ℝ, ∀ᶠ i in atTop, ∀ᶠ j in 𝓝 i,
    (riemannianBallOf g (center i) (a / scale i) ∩
      riemannianBallOf g (center j) (a / scale j)).Nonempty

namespace OverlappingMarkedCenterLimits
variable (D : OverlappingMarkedCenterLimits g)

include D in
/-- One marked cylinder sequence through escaping physical points follows by scalar
positivity and the center scale, without any covering assumption. -/
theorem exists_marked_sequence (H : SmoothCylindricalModel g f) :
    Nonempty (MarkedRoundCylinderSequence g (cocompact M)) := by
  obtain ⟨_,_,C,_⟩ := D.convergence.subseq (fun n : ℕ => (n : ℝ)) tendsto_natCast_atTop_atTop
  exact ⟨C.toEscapingOfSmoothModel H⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
include D in
/-- The physical all-center conclusion of the localization argument for a smooth
steady singularity model. Scalar positivity is deduced from the marked limit. -/
theorem spatial_limits (H : SmoothCylindricalModel g f) :
    HasSubsequentialScalarCylinderCharts g (cocompact M) id := by
  let _ : ConnectedSpace M := H.connected
  let _ : NoncompactSpace M := H.noncompact
  let _ : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace Cart M
  let _ : IsManifold I₄ 1 M := IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by decide)
  let _ : RiemannianBundle (fun x : M => TangentSpace I₄ x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle Cart (fun x : M => TangentSpace I₄ x) :=
    ⟨⟨g.inner,g.contMDiff.continuous,by intro x v w; rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I₄ M
  let _ : PseudoEMetricSpace M := inferInstance
  let _ : CompleteSpace M := H.complete.complete
  let _ : MetricSpace M := HopfRinow.riemMetricSpace (I := I₄) (M := M)
  let _ : ProperSpace M := HopfRinow.properSpace_riemMetric_of_complete_metric g H.complete
  have hnorm : IsMetricNorm g := fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm g x v
  have hball (x : M) (s : ℝ) : riemannianBallOf g x s = ball x s := by
    ext y
    change riemannianEDistOf g x y < ENNReal.ofReal s ↔ dist y x < s
    rw [dist_comm, HopfRinow.riemMetric_dist_eq (I := I₄)]
    exact (ENNReal.ofReal_toReal (riemannianEDistOf_ne_top g x y)) ▸
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg
  obtain ⟨a,ha⟩ := D.overlap
  simp_rw [hball] at ha
  obtain ⟨_,_,C,_⟩ := D.convergence.subseq (fun n : ℕ => (n : ℝ)) tendsto_natCast_atTop_atTop
  obtain ⟨n,hn⟩ := C.eventually_positive_center_scalar.exists
  have hR := H.scalar_positive_of_positive_at hn
  obtain ⟨E,hE⟩ := constant_hamiltonEnergy H.steady
  have hpos : 0 < E := by
    rw [← hE (C.chart n (C.angle,0))]
    exact add_pos_of_pos_of_nonneg hn (metric_inner_self_nonneg g _ _)
  exact D.convergence.charts_at_infinity_of_center_overlap hnorm hball H.steady
    (Real.sqrt_pos.mpr hpos) (fun x => (hE x).trans (Real.sq_sqrt hpos.le).symm) hR
    D.continuous_scale ha

end OverlappingMarkedCenterLimits

/-- The full smooth spherical-end conclusion from overlapping marked center limits. -/
def SmoothSphericalEndInput.ofOverlappingMarkedCenterLimits
    (hcenter : SmoothCylindricalModel g f → Nonempty (OverlappingMarkedCenterLimits g)) :
    SmoothSphericalEndInput g f :=
  .ofSpatialCylinderLimits (fun H => (hcenter H).some.spatial_limits H)
    (fun H => (hcenter H).some.exists_marked_sequence H)

end BryantBlueprint
