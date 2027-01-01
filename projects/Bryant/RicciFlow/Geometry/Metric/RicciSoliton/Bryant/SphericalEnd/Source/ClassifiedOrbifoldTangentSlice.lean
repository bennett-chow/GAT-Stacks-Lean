/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldSliceAffineHeight
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.AffineShrinkerClassification
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.CenterBands
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.UnderlyingSegments

/-!
# Classification of an orbifold shrinker slice with a measured parallel height

Completeness of the actual metric-flow slice descends through its distance
identification to the orbifold length metric. Once the parallel height
excludes singular points, this gives completeness of the smooth metric on
the whole regular locus. The complete three-dimensional factor in the
resulting product has the covering alternatives of Qin's classification.
-/
noncomputable section
open Set Filter Manifold Bamler Bundle
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open BryantBlueprint.SphericalEnd
open scoped Topology Manifold ContDiff
namespace BryantOrbifold.RiemannianMetric
universe u v
variable {I : Set ℝ} {P : MetricFlowPair.{u} I} {X : Type v} [MetricSpace X] {A : Atlas X}

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A complete metric-flow slice realized by an isolated four-orbifold
shrinker with a positive-energy regular parallel height is smooth and splits
as the classified product. Completeness and connectedness of the regular
metric are consequences here. -/
theorem classified_shrinker_of_regular_parallel_height (g : RiemannianMetric A)
    (t : P.times) (ht : (t : ℝ) ∈ interior I) (e : X ≃ᵢ P.flow.Slice t)
    (hd : ∀ x y, edist x y = g.lengthEDist x y)
    (hreg : ∀ x : A.regularOpen, P.flow.IsRegularPoint ⟨t, e x⟩)
    (f : C^∞⟮model, A.regularOpen; ℝ⟯) {σ : ℝ} (hσ : 0 < σ)
    (hf : gradientRicciSoliton g.regularMetric f σ) {K : ℝ} (hK : 0 < K)
    (h : HasRegularParallelHeight P.flow t K) :
    (∀ x, A.Regular x) ∧ Nonempty (ClassifiedShrinkerProduct g.regularMetric f σ hσ) := by
  let : SecondCountableTopology X := e.toHomeomorph.secondCountableTopology
  let : CompleteSpace X := (e.isometry.isUniformInducing.completeSpace_congr e.surjective).2
    inferInstance
  have he (x y : X) : edist (e x) (e y) = g.lengthEDist x y :=
    (e.isometry x y).trans (hd x y)
  obtain ⟨hR,B,hB⟩ := g.regular_and_unit_affine_of_parallel_height t ht e.toHomeomorph he
    hreg hK h
  let : Nonempty X := ⟨e.symm (Classical.choice (P.nonempty_slice t))⟩
  let : Nonempty A.regularOpen := ⟨⟨Classical.choice (inferInstance : Nonempty X),hR _⟩⟩
  let : ProperSpace X := properSpace_of_complete_chain_metric hd
  have hseg := _root_.Metric.exists_arclength_segment_of_isLengthSpace
    (g.isLengthSpace_of_chain_metric hd)
  let : ConnectedSpace A.regularOpen := g.connectedSpace_regularOpen_of_segments hd hseg
  let : LocallyCompactSpace A.regularOpen := ChartedSpace.locallyCompactSpace V _
  have hcomplete : DifferentialGeometry.RiemannianMetricComplete g.regularMetric := by
    constructor
    let _ : RiemannianBundle (fun x : A.regularOpen => TangentSpace model x) :=
      ⟨g.regularMetric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle V (fun x : A.regularOpen => TangentSpace model x) :=
      ⟨⟨g.regularMetric.inner,g.regularMetric.contMDiff.continuous,fun _ _ _ => rfl⟩⟩
    let Λ : EMetricSpace A.regularOpen := EMetricSpace.ofRiemannianMetric model _
    let _ : PseudoEMetricSpace A.regularOpen := Λ.toPseudoEMetricSpace
    let _ : UniformSpace A.regularOpen := Λ.toUniformSpace
    have hval : Isometry (Subtype.val : A.regularOpen → X) := fun x y =>
      (g.regularEDist_eq_ambient hd hseg x y).symm
    have hsurj : Function.Surjective (Subtype.val : A.regularOpen → X) := fun x => ⟨⟨x,hR x⟩,rfl⟩
    exact (hval.isUniformInducing.completeSpace_congr hsurj).2 inferInstance
  exact ⟨hR, classifiedShrinkerProduct_of_unit_affine (by simp [V]) g.regularMetric hcomplete
    f B hσ hf (fun x => (hB x).1) (fun x => (hB x).2)⟩

end BryantOrbifold.RiemannianMetric
