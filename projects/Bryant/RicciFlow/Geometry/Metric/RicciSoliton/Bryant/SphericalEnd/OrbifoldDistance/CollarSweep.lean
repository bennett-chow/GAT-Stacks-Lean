/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.CenterBands
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.InwardSide
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CenterObservation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldExterior.RegularInfinity

/-!
# The ambient sweep of the regular collars on a steady orbifold

The open regular inclusion preserves the collar, its scalar bounds and its
level. The regular minimizing lens gives compactness of the correct ambient
side and capture of the entire ambient center ball.
-/
open Set Filter Bundle Metric Manifold Function Topology
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology.ThreeManifold
open BryantBlueprint BryantBlueprint.SphericalEnd
noncomputable section
namespace BryantOrbifold.RiemannianMetric
variable {X : Type*} [MetricSpace X] [SecondCountableTopology X] [ProperSpace X]
  [ConnectedSpace X] [LocallyPathConnectedSpace X] {A : Atlas X} (g : RiemannianMetric A)

/-- A genuine regular pinched collar supplies the ambient collar used by the
neck sweep. No relatively compact side or regularity of the captured ambient
ball is supplied as a hypothesis. -/
def sweepingCollarOfPinched (hd : ∀ u v, edist u v = g.lengthEDist u v)
    (hseg : HasArclengthSegments X) (f : SmoothFunction A)
    (hs : gradientRicciSoliton g.regularMetric (-f.regularPotential) 0)
    {B : ℝ} (hB : 0 ≤ B)
    (hE : ∀ y, hamiltonEnergy g.regularMetric f.regularPotential y = B ^ 2)
    (hR : ∀ y, 0 ≤ metricScalarAt g.regularMetric y)
    {z : A.regularOpen} {r L b η : ℝ}
    (N : PinchedLevelNeck g.regularMetric f.regularPotential z r L b η) :
    SweepingLevelCollar g.scalar f z.val r L b η := by
  let e := (Subtype.val : A.regularOpen → X) ∘ N.collar
  obtain ⟨he,ha,hc,ho⟩ := g.ambient_bands_of_pinched_neck hd hseg N
  refine ⟨e,he,ha,hc,ho,?_,N.level,?_⟩
  · rintro _ ⟨q,hq,rfl⟩
    exact (g.regularScalar (N.collar q)).symm ▸ N.scalar _ ⟨q,hq,rfl⟩
  · intro hsep
    let C := levelNeckCollar e he
    let K := range (fun q => N.collar (q,0))
    have hK : IsCompact K := isCompact_range (N.openEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const))
    have hne : K.Nonempty := range_nonempty _
    have hmap : range (fun q => e (q,0)) = Subtype.val '' K := Set.range_comp _ _
    have hp (x : A.regularOpen) (hx : x ∈ K) : let v := gradFun g.regularMetric f.regularPotential x
        2 * ricciTensor g.regularMetric x v v < metricScalarAt g.regularMetric x *
          normGradSqFun g.regularMetric f.regularPotential x := by
      obtain ⟨y,rfl⟩ := hx
      exact N.pinched y
    have hband (y : RoundLink) : openCollarBand N.collar (1/4) ∈ 𝓝 (N.collar (y,0)) :=
      (N.openEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).mem_nhds
        ⟨(y,0),⟨mem_univ _,by norm_num,by norm_num⟩,rfl⟩
    rcases N.side with hneg | hpos
    · left
      apply g.isCompact_inward_side_of_regular_pinch hd hseg f.regularPotential hs hB hE hR
        hK hne C.isOpen_negativeSide ((C.frontier_negativeSide_of_disconnected hsep).subset.trans
          hmap.subset) _ hp
      rintro _ ⟨y,rfl⟩
      filter_upwards [hband y] with x hx hside
      obtain ⟨⟨q,t⟩,hqt,rfl⟩ := hx
      rw [N.level]
      exact hneg q t ⟨hqt.2.1,(C.toFun_mem_negativeSide_iff hsep q t).mp hside⟩
    · right
      apply g.isCompact_inward_side_of_regular_pinch hd hseg f.regularPotential hs hB hE hR
        hK hne C.isOpen_positiveSide ((C.frontier_positiveSide_of_disconnected hsep).subset.trans
          hmap.subset) _ hp
      rintro _ ⟨y,rfl⟩
      filter_upwards [hband y] with x hx hside
      obtain ⟨⟨q,t⟩,hqt,rfl⟩ := hx
      rw [N.level]
      exact hpos q t ⟨(C.toFun_mem_positiveSide_iff hsep q t).mp hside,hqt.2.2⟩

end BryantOrbifold.RiemannianMetric
