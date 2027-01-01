import RicciFlow.CheegerNaber2015.CodimensionTwo.Flat.EuclideanCoordinates

/-! Global metric and smooth Euclidean coordinates on a complete simply connected flat manifold. -/

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.Exponential Geometry.Connection Geometry.Curvature
  Tensor0SBundle

local notation "Euc" n => EuclideanSpace ℝ (Fin n)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- A complete simply connected flat manifold is globally isometric and
smoothly diffeomorphic to the standard Euclidean space of its dimension. -/
theorem exists_euclidean_diffeomorph_of_simplyConnected_flat [SimplyConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hR : ∀ x (X Y Z : TangentSpace I x), riemannOp (LeviCivita g) x X Y Z = 0) (p : M) :
    ∃ J : Diffeomorph 𝓘(ℝ, Euc (Module.finrank ℝ E)) I (Euc (Module.finrank ℝ E)) M ∞,
      Diffeomorph.pullbackMetricCross g J = Geometry.standardEuclideanMetric _ := by
  let : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let (x : M) : NormedAddCommGroup (TangentSpace I x) :=
    (g.toRiemannianMetric.toCore x).toNormedAddCommGroupOfTopology
      (g.toRiemannianMetric.continuousAt x) (g.toRiemannianMetric.isVonNBounded x)
  let (x : M) : InnerProductSpace ℝ (TangentSpace I x) :=
    .ofCoreOfTopology (g.toRiemannianMetric.toCore x)
      (g.toRiemannianMetric.continuousAt x) (g.toRiemannianMetric.isVonNBounded x)
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  let : CompleteSpace M := hg.complete
  have hEnorm : IsMetricNorm (I := I) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  exact exists_euclidean_diffeomorph_of_constant_inner_chart g p
    (expMapIntrinsicDiffeomorphOfRiemannOpEqZero g hEnorm hR p)
    (expMapIntrinsic_diffeomorph_isometry_of_riemannOp_eq_zero g hEnorm hR p)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [ConnectedSpace M] in
/-- A globally isometric Euclidean coordinate chart also realizes distances
for the original intrinsic Riemannian length metric. -/
theorem edistOf_euclidean_diffeomorph (g : SmoothRiemannianMetric I M) {n : ℕ}
    (J : Diffeomorph 𝓘(ℝ, Euc n) I (Euc n) M ∞)
    (hJ : Diffeomorph.pullbackMetricCross g J = Geometry.standardEuclideanMetric _)
    (x y : Euc n) : riemannianEDistOf g (J x) (J y) = edist x y := by
  rw [← Geometry.Metric.edistOf_pullbackMetricCross g J, hJ,
    Geometry.riemannianEDistOf_standardEuclideanMetric]

end DifferentialGeometry
