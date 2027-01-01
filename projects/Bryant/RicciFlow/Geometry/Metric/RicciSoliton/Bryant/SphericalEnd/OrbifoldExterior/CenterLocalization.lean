/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.CollarSweep
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.ScalarLower
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldExterior.MarkedEnd
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CenterModelInput

/-!
# Orbifold center-to-end localization

Smooth marked limits at one-parameter heat
centers imply scalar-normalized limits at all spatially escaping regular points and
the entire orbifold spherical-end conclusion. A global potential lower bound and
compactness of the singular set are not premises.
-/
open Set Filter Manifold Function Metric
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open BryantBlueprint BryantBlueprint.SphericalEnd
noncomputable section
namespace BryantOrbifold
variable {X : Type*} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}

/-- Spatial curvature charts and one fully marked escaping sequence, from the regular
center family of the original ambient orbifold. -/
theorem CylindricalModel.spatial_limits_of_marked_centers (H : CylindricalModel g f)
    (D : OverlappingMarkedCenterLimits g.regularMetric) :
    HasSubsequentialScalarCylinderCharts g.regularMetric
      (comap (Subtype.val : A.regularOpen → X) (cocompact X)) id ∧
    Nonempty (MarkedRoundCylinderSequence g.regularMetric
      (comap (Subtype.val : A.regularOpen → X) (cocompact X))) := by
  let : ConnectedSpace X := H.connected
  let : NoncompactSpace X := H.noncompact
  let : CompleteSpace X := H.complete
  let : ProperSpace X := properSpace_of_complete_chain_metric H.length
  let : LocallyCompactSpace A.regularOpen := ChartedSpace.locallyCompactSpace V _
  let : LocallyPathConnectedSpace X :=
    LocallyPathConnectedSpace.of_bases (fun _ => Metric.nhds_basis_ball)
    (fun x _ hr => g.isPathConnected_ball H.length x hr)
  obtain ⟨_,_,C,_⟩ := D.convergence.subseq (fun n : ℕ => (n : ℝ)) tendsto_natCast_atTop_atTop
  obtain ⟨m, hm⟩ := C.eventually_positive_center_scalar.exists
  let o := C.chart m (C.angle,0)
  have hpo : 0 < g.scalar o.val := (g.regularScalar o) ▸ hm
  have hnonneg := H.scalar_nonneg_of_positive_regular_point o hpo
  have hpos (x : X) : 0 < g.scalar x := by
    by_contra! h
    have hz := le_antisymm h (hnonneg x)
    exact hpo.ne' ((scalar_eq_of_global_minimum H.steady x (fun y => hz.trans_le (hnonneg y))
      o.val).trans hz)
  obtain ⟨E,hE⟩ := constant_hamilton_energy H.steady
  have he (y : A.regularOpen) : hamiltonEnergy g.regularMetric f.regularPotential y = E := by
    change metricScalarAt _ y + normGradSqFun _ _ y = E
    rw [g.regularScalar,← RiemannianMetric.regularEnergy,hE]
  have hEp : 0 < E := by
    rw [← he o]
    exact add_pos_of_pos_of_nonneg hm (metric_inner_self_nonneg _ _ _)
  let hseg : RiemannianMetric.HasArclengthSegments X := H.exists_arclength_segment
  have hball := g.regularBall_eq_preimage H.length hseg
  obtain ⟨a,ha⟩ := D.overlap
  have hov : ∀ᶠ i in atTop, ∀ᶠ l in 𝓝 i,
      (ball (D.center i).val (a / D.scale i) ∩ ball (D.center l).val (a / D.scale l)).Nonempty := by
    filter_upwards [ha] with i hi
    filter_upwards [hi] with l hl
    obtain ⟨v,hv,hw⟩ := hl
    exact ⟨v.val,(hball _ _).subset hv,(hball _ _).subset hw⟩
  have hs := RiemannianMetric.steady_regular_of_lifts H.steady
  constructor
  · exact D.convergence.spatial_limits_of_ambient_collars Subtype.val hball hs he
      g.scalar f g.continuous_scalar hpos f.continuous hEp
      (fun _ hx => scalar_eq_hamiltonConstant_of_localExtr g f hE hx)
      (fun N => g.sweepingCollarOfPinched H.length hseg f hs (Real.sqrt_nonneg E)
        (fun y => (he y).trans (Real.sq_sqrt hEp.le).symm)
        (fun y => (g.regularScalar y) ▸ hnonneg y.val) N) D.continuous_scale hov
  · have hzero := C.scalar_tendsto_zero (z := fun _ => (C.angle,0)) (.of_forall fun _ => by simp)
    refine ⟨{ C with center_escapes := tendsto_comap_iff.mpr ?_ }⟩
    apply hasBasis_cocompact.tendsto_right_iff.mpr
    intro K hK
    rcases K.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨y,hy,hmin⟩ := hK.exists_isMinOn hne g.continuous_scalar.continuousOn
    filter_upwards [hzero.eventually_lt_const (hpos y)] with n hn
    rw [g.regularScalar] at hn
    exact fun hx => hn.not_ge (hmin hx)

/-- The smooth-locus center hypothesis is sufficient for the full orbifold
spherical-end contract, including the orbifold and its underlying end. -/
def SphericalEndInput.ofMarkedCenters
    (hcenter : CylindricalModel g f → Nonempty (OverlappingMarkedCenterLimits g.regularMetric)) :
    SphericalEndInput g f :=
  .ofSpatialCylinderLimits
    (fun H => (H.spatial_limits_of_marked_centers (hcenter H).some).1)
    (fun H => (H.spatial_limits_of_marked_centers (hcenter H).some).2)

end BryantOrbifold
