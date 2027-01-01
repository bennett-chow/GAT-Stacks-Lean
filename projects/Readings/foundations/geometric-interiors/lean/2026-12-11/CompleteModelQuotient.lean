import DifferentialGeometry.Geometry.Metric.LocalIsometryCovering
import DifferentialGeometry.Geometry.Metric.PullbackCompleteness
import DifferentialGeometry.Topology.Covering.DeckDiffeomorph
import DifferentialGeometry.Topology.Covering.QuotientDiffeomorph
import DifferentialGeometry.Topology.Covering.SimplyConnectedCover
import DifferentialGeometry.Topology.FiberBundle.Separation
import DifferentialGeometry.Geometry.Thurston.Descent
import DifferentialGeometry.Geometry.Thurston.SphericalProductUniversalCover

/-! # Complete local model maps and their deck quotients -/

noncomputable section

open DifferentialGeometry Function Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlowStacksProject.CompleteModels

variable {E F A B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace A] [TopologicalSpace B]
  {I : ModelWithCorners ℝ E A} {J : ModelWithCorners ℝ F B}
  {X M : Type*} [TopologicalSpace X] [ChartedSpace A X] [IsManifold I ∞ X]
  [T2Space X] [SigmaCompactSpace X] [TopologicalSpace M] [ChartedSpace B M]
  [IsManifold J ∞ M] [T2Space M]

/-- A tensor identity on each tangent space of the original map. -/
def preservesMetric (g : SmoothRiemannianMetric I X) (h : SmoothRiemannianMetric J M)
    (p : X → M) : Prop :=
  ∀ (x : X) (v w : TangentSpace I x),
    h.inner (p x) (mfderiv I J p x v) (mfderiv I J p x w) = g.inner x v w

/-- Once a developing local isometry into a simply connected model exists, a
complete connected source maps isometrically onto the whole model. -/
theorem developing_is_global [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [J.Boundaryless]
    [ConnectedSpace X] [SimplyConnectedSpace M]
    (g : SmoothRiemannianMetric I X) (h : SmoothRiemannianMetric J M)
    (hg : RiemannianMetricComplete g) {p : X → M}
    (hp : IsLocalDiffeomorph I J ∞ p) (hmetric : preservesMetric g h p) :
    ∃ e : X ≃ₘ⟮I, J⟯ M, (∀ x, e x = p x) ∧ Diffeomorph.pullbackMetricCross h e = g ∧
      ∀ x y, riemannianEDistOf g x y = riemannianEDistOf h (p x) (p y) := by
  have : LocallyPathConnectedSpace B := J.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace B M
  obtain ⟨hc, _⟩ := isCoveringMap_of_isLocalIsometry g h hg hp hmetric
  let e := hp.diffeomorphOfBijective hc.bijective_of_simplyConnected
  have he : Diffeomorph.pullbackMetricCross h e = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    exact (Diffeomorph.pullbackMetricCross_inner h e x v w).trans (hmetric x v w)
  refine ⟨e, fun _ => rfl, he, fun x y => ?_⟩
  rw [← he]
  exact riemannianEDistOf_pullbackMetricCross h e x y

omit [SigmaCompactSpace X] [T2Space M] in
/-- A deck map is an isometry for the given metric. The chain rule applied
to p ∘ γ = p controls the two derivatives in the metric pullback. -/
theorem deck_preserves_distance (g : SmoothRiemannianMetric I X)
    (h : SmoothRiemannianMetric J M) {p : X → M} (hp : IsLocalDiffeomorph I J ∞ p)
    (hmetric : preservesMetric g h p) (γ : coveringDeckGroup p) :
    ∀ x y, riemannianEDistOf g (γ • x) (γ • y) = riemannianEDistOf g x y := by
  let F := coveringDeckGroupDiffeomorph hp γ
  have hcomp : p ∘ F = p := funext (coveringDeckGroup_map γ)
  have hder (x : X) :
      mfderiv I J p (F x) ∘L mfderiv I I (F : X → X) x = mfderiv I J p x := by
    have ht := mfderiv_comp x (hp.contMDiff.mdifferentiableAt (by simp))
      (F.contMDiff.mdifferentiableAt (by simp))
    rw [hcomp] at ht
    exact ht.symm
  have he : Diffeomorph.pullbackMetricCross g F = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [Diffeomorph.pullbackMetricCross_inner, ← hmetric (F x), ← hmetric x]
    have hv := congrArg (fun L => L v) (hder x)
    have hw := congrArg (fun L => L w) (hder x)
    simp only [ContinuousLinearMap.comp_apply] at hv hw
    rw [hv, hw, show p (F x) = p x from congrFun hcomp x]
  intro x y
  have hd := riemannianEDistOf_pullbackMetricCross g F x y
  rw [he] at hd
  exact hd.symm

/-- A complete simply connected model mapping locally isometrically into a
connected manifold covers it. Its deck group acts freely and properly, its
orbits are exactly the fibers, and the resulting quotient is the given manifold. -/
theorem quotient_from_model [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [J.Boundaryless]
    [SimplyConnectedSpace X] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I X) (h : SmoothRiemannianMetric J M)
    (hg : RiemannianMetricComplete g) {p : X → M}
    (hp : IsLocalDiffeomorph I J ∞ p) (hmetric : preservesMetric g h p) :
    IsCoveringMap p ∧ Surjective p ∧
      (∀ γ : coveringDeckGroup p, ∀ x : X, γ • x = x → γ = 1) ∧
      ProperlyDiscontinuousSMul (coveringDeckGroup p) X ∧
      (∀ x y, p x = p y ↔ ∃ γ : coveringDeckGroup p, γ • x = y) ∧
      (∀ γ : coveringDeckGroup p, ∀ x y,
        riemannianEDistOf g (γ • x) (γ • y) = riemannianEDistOf g x y) ∧
      ∃ q : MulAction.orbitRel.Quotient (coveringDeckGroup p) X ≃ₜ M,
        ∀ x, q (Quotient.mk'' x) = p x := by
  have : LocallyPathConnectedSpace A := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace A X
  obtain ⟨hc, hsurj⟩ := isCoveringMap_of_isLocalIsometry g h hg hp hmetric
  refine ⟨hc, hsurj, coveringDeckGroup_eq_one_of_apply_eq hc,
    coveringDeckGroup_properlyDiscontinuousSMul hc hsurj, ?_,
    deck_preserves_distance g h hp hmetric, coveringDeckGroupQuotientHomeomorph hc hsurj,
    coveringDeckGroupQuotientHomeomorph_apply hc hsurj⟩
  intro x y
  exact eq_comm.trans (coveringDeckGroup_apply_eq_iff hc)


/-- The quotient by the actual deck action carries its usual smooth structure.
The quotient metric pulls back to g on the model and corresponds to h under
the diffeomorphism sending [x] to p(x). -/
def SmoothOrbitMetric (g : SmoothRiemannianMetric I X) (h : SmoothRiemannianMetric J M)
    {p : X → M} (hp : IsLocalDiffeomorph I J ∞ p)
    (hc : IsQuotientCoveringMap p (coveringDeckGroup p))
    (hd : ProperlyDiscontinuousSMul (coveringDeckGroup p) X) : Prop :=
  let _ : LocallyCompactSpace A := I.locallyCompactSpace
  let _ : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace A X
  let _ := hc.isCancelSMul
  let _ := hd
  let _ : ContMDiffConstSMul I ∞ (coveringDeckGroup p) X := ⟨coveringDeckGroup_contMDiff hp⟩
  let Q := MulAction.orbitRel.Quotient (coveringDeckGroup p) X
  ∃ e : Q ≃ₘ⟮I, J⟯ M, (∀ x, e (Quotient.mk'' x) = p x) ∧
    ∃ k : SmoothRiemannianMetric I Q, RiemannianMetricComplete k ∧
      Diffeomorph.pullbackMetricCross h e = k ∧
      localPullMetric k Quotient.mk'' (GC.Geometry.isLocalDiffeomorph_orbitMk I (coveringDeckGroup p) X) = g

/-- Construct the smooth quotient and prove completeness and both metric identities. -/
theorem smooth_quotient_from_model [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [J.Boundaryless]
    [SimplyConnectedSpace X] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I X) (h : SmoothRiemannianMetric J M)
    (hg : RiemannianMetricComplete g) {p : X → M}
    (hp : IsLocalDiffeomorph I J ∞ p) (hi : preservesMetric g h p) :
    ∃ hc hd, SmoothOrbitMetric g h hp hc hd := by
  have : LocallyPathConnectedSpace A := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace A X
  obtain ⟨hcov, hsurj⟩ := isCoveringMap_of_isLocalIsometry g h hg hp hi
  let hc := isQuotientCoveringMap_coveringDeckGroup hcov hsurj
  let hd := coveringDeckGroup_properlyDiscontinuousSMul hcov hsurj
  refine ⟨hc, hd, ?_⟩
  let _ : LocallyCompactSpace A := I.locallyCompactSpace
  let _ : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace A X
  let _ := hc.isCancelSMul
  let _ : ContMDiffConstSMul I ∞ (coveringDeckGroup p) X := ⟨coveringDeckGroup_contMDiff hp⟩
  let Q := MulAction.orbitRel.Quotient (coveringDeckGroup p) X
  let q : X → Q := Quotient.mk''
  let hq := GC.Geometry.isLocalDiffeomorph_orbitMk I (coveringDeckGroup p) X
  let e := hc.orbitRelQuotientDiffeomorph hp
  let k := Diffeomorph.pullbackMetricCross h e
  have hcomp : (e : Q → M) ∘ q = p := funext (hc.orbitRelQuotientDiffeomorph_apply hp)
  have hmetric : localPullMetric k q hq = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    have hder : mfderiv I J e (q x) ∘L mfderiv I I q x = mfderiv I J p x := by
      have ht := mfderiv_comp x (e.contMDiff.mdifferentiableAt (by simp))
        (hq.contMDiff.mdifferentiableAt (by simp))
      rw [hcomp] at ht
      exact ht.symm
    rw [localPullMetric_inner, Diffeomorph.pullbackMetricCross_inner]
    have hv := congrArg (fun L => L v) hder
    have hw := congrArg (fun L => L w) hder
    simp only [ContinuousLinearMap.comp_apply] at hv hw
    rw [hv, hw, show e (q x) = p x from congrFun hcomp x]
    exact hi x v w
  refine ⟨e, hc.orbitRelQuotientDiffeomorph_apply hp, k, ?_, rfl, hmetric⟩
  exact RiemannianMetricComplete.of_coveringMap_localPullMetric g k hq
    (GC.Geometry.isCoveringMap_orbitMk (coveringDeckGroup p) X) Quotient.mk''_surjective hmetric hg

open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions GC.Geometry
open DifferentialGeometry.Geometry DifferentialGeometry.Topology

private local instance cylinderDimension : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)) :=
  ⟨by simp⟩

/-- The complete product atlas of a closed, connected three-manifold supplies
the map itself. The quotient carries the metric in that given atlas. -/
theorem spherical_product_atlas_is_quotient
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    (h : SmoothRiemannianMetric (𝓡 3) N) (hcomplete : DifferentialGeometry.RiemannianMetricComplete h)
    (atlas : ModelAtlas h sphericalProductModelMetric) :
    ∃ (p : SpatialNeckCylinder → N) (hp : IsLocalDiffeomorph SpatialNeckCylinderModel (𝓡 3) ∞ p),
      preservesMetric sphericalProductModelMetric h p ∧
      ∃ hc hd, SmoothOrbitMetric sphericalProductModelMetric h hp hc hd := by
  let : SimplyConnectedSpace SpatialNeckCylinder := simplyConnectedSpace_sphereTwo_prod_real
  obtain ⟨p, hp, hmetric⟩ := SphericalProduct.exists_developing_of_modelAtlas h hcomplete atlas
  exact ⟨p, hp, hmetric, smooth_quotient_from_model sphericalProductModelMetric h
    sphericalProductModel_complete hp hmetric⟩

end RicciFlowStacksProject.CompleteModels
