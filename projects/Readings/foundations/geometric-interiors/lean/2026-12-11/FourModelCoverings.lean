import DifferentialGeometry.Geometry.Comparison.BonnetMyers.Compactness
import DifferentialGeometry.Geometry.Curvature.Metric.ConstantRicci
import DifferentialGeometry.Geometry.Curvature.Metric.Sectional
import DifferentialGeometry.Geometry.Exponential.Flat.FlatMetricCover
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Geometrization
import DifferentialGeometry.Geometry.Hyperbolic.HaarCovolume
import DifferentialGeometry.Geometry.Hyperbolic.ProjectionMetric
import DifferentialGeometry.Geometry.Hyperbolic.ProjectiveDeckGroup
import DifferentialGeometry.Geometry.Hyperbolic.ProjectiveQuotient
import DifferentialGeometry.Geometry.Hyperbolic.ThinRegionCharts
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.PositiveSpaceForm
import DifferentialGeometry.Geometry.Thurston.ConstantCurvatureAtlas
import DifferentialGeometry.Geometry.Thurston.HyperbolicPieceCover
import DifferentialGeometry.Geometry.Thurston.SphericalProductUniversalCover
import DifferentialGeometry.Topology.Covering.DeckGroup
import DifferentialGeometry.Topology.Covering.FiniteDeckGroup
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.NoCuts
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusDecompositionPresentation
import DifferentialGeometry.Topology.ThreeManifold.TorusCut.Coverage
import DifferentialGeometry.Topology.ThreeManifold.TorusCut.TorusCylinder
import Mathlib.Geometry.Manifold.ImmersionDiff

/-! # The pieces as open subsets of the prime -/

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology GC.Endpoint Set
open scoped Manifold ContDiff

namespace RicciFlowStacksProject.GeometricPieces

universe u
variable {P : ConnectedClosedOrientedManifold.{u} 3} (D : GC.Topology.TorusDecomposition P)

local notation "Piece " j => D.carrier.pieceInterior (D.components.piece j)

/-- The point in the original prime represented by a point of a piece interior. -/
def pointInPrime (j : Fin D.components.count) (x : Piece j) : P.Carrier :=
  D.interiorDiffeomorph (⟨x.val, x.property.2⟩ : D.carrier.interior)

theorem pointInPrime_eq (j : Fin D.components.count) (x : Piece j) :
    pointInPrime D j x = D.reconstruction.val (D.boundary.quotientMap x.val) :=
  D.interiorDiffeomorph_apply _

private def innerPatch (j : Fin D.components.count) : TopologicalSpace.Opens D.carrier.interior :=
  ⟨Subtype.val ⁻¹' (D.components.piece j : Set D.carrier.Carrier),
    (D.components.piece j).isOpen.preimage continuous_subtype_val⟩

/-- An actual open region in the given prime, obtained by restoring the complement
of its torus seams. Its points are measured by the descended complete metric. -/
def region (j : Fin D.components.count) : TopologicalSpace.Opens P.Carrier :=
  ⟨Subtype.val '' (D.interiorDiffeomorph '' (innerPatch D j : Set D.carrier.interior)),
    D.interiorImage.isOpen.isOpenMap_subtype_val _
      (D.interiorDiffeomorph.toHomeomorph.isOpenMap _ (innerPatch D j).isOpen)⟩

theorem region_eq_image (j : Fin D.components.count) :
    (region D j : Set P.Carrier) =
      (D.reconstruction.val ∘ D.boundary.quotientMap) ''
        (Piece j : Set D.carrier.Carrier) := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x.val, ⟨hx, x.property⟩, (D.interiorDiffeomorph_apply x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    let w : D.carrier.interior := ⟨x, hx.2⟩
    exact ⟨_, ⟨w, hx.1, rfl⟩, D.interiorDiffeomorph_apply w⟩

private theorem region_mem_interior {j : Fin D.components.count} {y : P.Carrier}
    (hy : y ∈ region D j) : y ∈ D.interiorImage := by
  obtain ⟨z, _, rfl⟩ := hy
  exact z.property

private def regionToInterior (j : Fin D.components.count) (y : region D j) : D.interiorImage :=
  ⟨y.val, region_mem_interior D y.property⟩

private theorem region_preimage_mem (j : Fin D.components.count) (y : region D j) :
    D.interiorDiffeomorph.symm (regionToInterior D j y) ∈ innerPatch D j := by
  obtain ⟨z, ⟨x, hx, rfl⟩, hz⟩ := y.property
  have eq : regionToInterior D j y = D.interiorDiffeomorph x := Subtype.ext hz.symm
  rwa [eq, D.interiorDiffeomorph.symm_apply_apply]

/-- Restrict the reconstruction diffeomorphism to one embedded open region. -/
def pieceChart (j : Fin D.components.count) : (Piece j) ≃ₘ⟮D.carrier.model, 𝓡 3⟯ region D j where
  toFun x := ⟨pointInPrime D j x, by
    exact ⟨_, ⟨⟨x.val,x.property.2⟩, x.property.1, rfl⟩, rfl⟩⟩
  invFun y :=
    let x := D.interiorDiffeomorph.symm (regionToInterior D j y)
    ⟨x.val, region_preimage_mem D j y, x.property⟩
  left_inv x := by
    apply Subtype.ext
    exact congrArg (fun z : D.carrier.interior => z.val) (D.interiorDiffeomorph.symm_apply_apply
      (⟨x.val,x.property.2⟩ : D.carrier.interior))
  right_inv y := by
    apply Subtype.ext
    exact congrArg (fun z : D.interiorImage => z.val) (D.interiorDiffeomorph.apply_symm_apply (regionToInterior D j y))
  contMDiff_toFun := by
    have hinc : ContMDiff D.carrier.model D.carrier.model ∞
        (fun x : Piece j => (⟨x.val,x.property.2⟩ : D.carrier.interior)) :=
      (ContMDiff.subtypeVal_comp_iff _ _).mp contMDiff_subtype_val
    exact (ContMDiff.subtypeVal_comp_iff _ _).mp
      ((contMDiff_subtype_val (U := D.interiorImage)).comp (D.interiorDiffeomorph.contMDiff.comp hinc))
  contMDiff_invFun := by
    have hinc : ContMDiff (𝓡 3) (𝓡 3) ∞ (regionToInterior D j) :=
      (ContMDiff.subtypeVal_comp_iff _ _).mp contMDiff_subtype_val
    exact (ContMDiff.subtypeVal_comp_iff _ _).mp
      ((contMDiff_subtype_val (U := D.carrier.interior)).comp (D.interiorDiffeomorph.symm.contMDiff.comp hinc))

/-- The rebuilt regions partition the exact complement of the embedded cutting tori. -/
theorem regions_cover_and_disjoint :
    (⋃ j, (region D j : Set P.Carrier)) =
        (⋃ k, Set.range (D.reconstructionAtlas.torusInPrime D.reconstruction k))ᶜ ∧
      Pairwise (fun i j => Disjoint (region D i : Set P.Carrier) (region D j)) := by
  simp only [region_eq_image]
  exact ⟨D.iUnion_image_pieceInterior, fun _ _ hij => D.disjoint_image_pieceInterior hij⟩

instance regionSigmaCompact (j : Fin D.components.count) : SigmaCompactSpace (region D j) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen (𝓡 3) (region D j).isOpen)

private theorem component_of_open_partition {X A : Type*} [TopologicalSpace X]
    (O : A → Set X) (hop : ∀ i, IsOpen (O i)) (hcon : ∀ i, IsConnected (O i))
    (hd : Pairwise (fun i j => Disjoint (O i) (O j))) (j : A) {x : X} (hx : x ∈ O j) :
    connectedComponentIn (⋃ i, O i) x = O j := by
  let V := ⋃ b : {k : A // k ≠ j}, O b.val
  have hpart : (⋃ k, O k) = O j ∪ V := by
    ext y
    constructor
    · intro hy
      obtain ⟨k, hk⟩ := mem_iUnion.mp hy
      by_cases h : k = j
      · subst k
        exact Or.inl hk
      · exact Or.inr (mem_iUnion.mpr ⟨⟨k,h⟩, hk⟩)
    · rintro (hu | hv)
      · exact mem_iUnion.mpr ⟨j,hu⟩
      · obtain ⟨b, hb⟩ := mem_iUnion.mp hv
        exact mem_iUnion.mpr ⟨b.val,hb⟩
  have hdis : Disjoint (O j) V := by
    rw [Set.disjoint_left]
    intro y hy hv
    obtain ⟨k, hk⟩ := mem_iUnion.mp hv
    exact Set.disjoint_left.mp (hd k.property.symm) hy hk
  rw [hpart]
  exact subset_antisymm
    (IsPreconnected.subset_left_of_subset_union (hop j) (isOpen_iUnion (fun i : {k : A // k ≠ j} => hop i.val))
      hdis (connectedComponentIn_subset _ _) ⟨x, mem_connectedComponentIn (Or.inl hx), hx⟩
      isPreconnected_connectedComponentIn)
    ((hcon j).isPreconnected.subset_connectedComponentIn hx subset_union_left)

/-- Every point off the tori belongs to one actual connected component of the
open complement. The equality is of subsets of the original prime. -/
theorem component_of_complement (j : Fin D.components.count) {x : P.Carrier}
    (hx : x ∈ region D j) :
    connectedComponentIn (⋃ k, range (D.reconstructionAtlas.torusInPrime D.reconstruction k))ᶜ x =
      (region D j : Set P.Carrier) := by
  rw [← (regions_cover_and_disjoint D).1]
  refine component_of_open_partition (fun i => (region D i : Set P.Carrier))
    (fun i => (region D i).isOpen) (fun i => ?_) (regions_cover_and_disjoint D).2 j hx
  apply isConnected_iff_connectedSpace.mpr
  exact (pieceChart D i).toHomeomorph.connectedSpace_iff.mp (D.components.interior_connected i)

/-- Transport the given local model and its complete metric to the open subset
of the prime itself, using the smooth structure inherited from that prime. -/
def geometryInPrime (j : Fin D.components.count) (G : D.carrier.InteriorGeometry (D.components.piece j)) :
    GC.Geometry.GeometricStructure (𝓡 3) (region D j) := by
  letI := Manifold.interiorChartedSpace D.carrier.model ∞ (M := Piece j)
  letI := Manifold.interiorIsManifold D.carrier.model ∞ (M := Piece j)
  exact G.pullback ((pieceChart D j).symm.trans (Manifold.interiorAtlasDiffeomorph D.carrier.model ∞))

/-- Every reconstructed region is nonempty, as each cut-piece interior is connected. -/
theorem region_nonempty (j : Fin D.components.count) : (region D j : Set P.Carrier).Nonempty := by
  obtain ⟨x⟩ := (D.components.interior_connected j).toNonempty
  exact ⟨(pieceChart D j x).val, (pieceChart D j x).property⟩

/-- Without a cutting torus the component is the entire prime. -/
theorem whole_prime_of_no_cuts (h : D.boundary.count = 0) (j : Fin D.components.count) :
    (region D j : Set P.Carrier) = univ := by
  have : IsEmpty (Fin D.boundary.count) := ⟨fun i => (Fin.cast h i).elim0⟩
  obtain ⟨x,hx⟩ := region_nonempty D j
  have he := component_of_complement D j hx
  simpa only [iUnion_of_empty, compl_empty, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
    using he.symm

/-- An empty torus family has exactly one (nonempty) geometric piece. -/
theorem one_region_of_no_cuts (h : D.boundary.count = 0) : D.components.count = 1 := by
  have hpos := D.components.count_pos
  by_contra hc
  have ht : 1 < D.components.count := by omega
  let i : Fin D.components.count := ⟨0,hpos⟩
  let j : Fin D.components.count := ⟨1,ht⟩
  have hij : i ≠ j := by intro he; exact Nat.zero_ne_one (congrArg Fin.val he)
  obtain ⟨x,hx⟩ := region_nonempty D j
  have hi : x ∈ (region D i : Set P.Carrier) := by
    rw [whole_prime_of_no_cuts D h i]
    trivial
  exact Set.disjoint_left.mp ((regions_cover_and_disjoint D).2 hij) hi hx

/-- Even for an unspecified cut, a finite fundamental group cannot contain the
image of the torus group; change basepoint to the one specified in the hypothesis. -/
theorem finite_fundamental_group_forbids_cuts
    (x₀ : P.Carrier) [Finite (FundamentalGroup P.Carrier x₀)]
    (inj : D.reconstructionAtlas.Incompressible D.reconstruction) :
    D.boundary.count = 0 := by
  by_contra h
  let i : Fin D.boundary.count := ⟨0, Nat.pos_of_ne_zero h⟩
  let T := D.reconstructionAtlas.torusInPrime D.reconstruction i
  let p : GC.Endpoint.Torus := (1, 1)
  have embed : Function.Injective (FundamentalGroup.map T p) := inj i p
  let changePoint := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (T p) x₀
  let f : Multiplicative ℤ × Multiplicative ℤ → FundamentalGroup P.Carrier x₀ :=
    changePoint ∘ (FundamentalGroup.map T p) ∘ GC.Topology.torusFundamentalGroup.symm
  have hf : Function.Injective f :=
    changePoint.injective.comp (embed.comp GC.Topology.torusFundamentalGroup.symm.injective)
  let := Finite.of_injective f hf
  exact not_finite (Multiplicative ℤ × Multiplicative ℤ)

/-- On a finite-fundamental-group prime there is a single region and it is the whole prime. -/
theorem finite_prime_has_one_region (x : P.Carrier) [Finite (FundamentalGroup P.Carrier x)]
    (hj : D.reconstructionAtlas.Incompressible D.reconstruction) :
    D.boundary.count = 0 ∧ D.components.count = 1 ∧
      ∀ j, (region D j : Set P.Carrier) = univ := by
  have hz := finite_fundamental_group_forbids_cuts D x hj
  exact ⟨hz, one_region_of_no_cuts D hz, whole_prime_of_no_cuts D hz⟩


/-- Forget the geometry, retaining the exact tori and reconstruction of a
geometrization certificate. All underlying data here agree definitionally. -/
def cutting (C : GeometricDecomposition P) : GC.Topology.TorusDecomposition P where
  carrier := C.carrier
  components := C.components
  boundary := C.boundary
  reconstructionAtlas := C.assembly
  reconstruction := C.reconstruction
  leftPiece := C.leftPiece
  rightPiece := C.rightPiece
  left_owned := C.left_owned
  right_owned := C.right_owned

local instance certifiedRegionSigma (C : GeometricDecomposition P) (j : Fin C.components.count) :
    SigmaCompactSpace (region (cutting C) j) := regionSigmaCompact (cutting C) j

/-- Read the Thurston model label in the boundaryless interior atlas. -/
def chosenModel (C : GeometricDecomposition P) (j : Fin C.components.count) : GC.Geometry.ThurstonModel := by
  letI := Manifold.interiorChartedSpace C.carrier.model ∞ (M := C.carrier.pieceInterior (C.components.piece j))
  letI := Manifold.interiorIsManifold C.carrier.model ∞ (M := C.carrier.pieceInterior (C.components.piece j))
  exact (C.geometry j).model

/-- Use the geometry delivered by the certificate on the actual open region. -/
def certifiedGeometry (C : GeometricDecomposition P) (j : Fin C.components.count) :
    GC.Geometry.GeometricStructure (𝓡 3) (region (cutting C) j) :=
  geometryInPrime (cutting C) j (C.geometry j)

/-- The full conclusion retains the model named by the same certificate. -/
theorem complete_component (C : GeometricDecomposition P) (j : Fin C.components.count) :
    ∃ g : GC.Geometry.GeometricStructure (𝓡 3) (region (cutting C) j),
      g.model = chosenModel C j ∧ ∀ x ∈ region (cutting C) j,
      connectedComponentIn (⋃ k, range (C.assembly.torusInPrime C.reconstruction k))ᶜ x =
        (region (cutting C) j : Set P.Carrier) := by
  exact ⟨certifiedGeometry C j, rfl, fun _ hx => component_of_complement (cutting C) j hx⟩

/-- The round metric itself supplies a complete spherical atlas via the identity. -/
def roundSphereGeometry : GC.Geometry.GeometricStructure (𝓡 3) standardThreeSphere.Carrier where
  model := .spherical
  metric := GC.Geometry.sphericalModelMetric
  complete := GC.Geometry.sphericalModel_complete
  atlas := by
    change GC.Geometry.ModelAtlas GC.Geometry.sphericalModelMetric GC.Geometry.sphericalModelMetric
    exact GC.Geometry.ModelAtlas.refl _
  hyperbolic_finite_volume := by intro h; cases h

/-- With the round sphere and its empty torus family, the component carrying
the spherical metric is literally the entire three-sphere. -/
theorem sphere_has_full_spherical_region :
    let P := standardThreeSphere
    let C := NoCuts.geometricDecomposition P roundSphereGeometry
    ∃ j : Fin C.components.count, (region (cutting C) j : Set P.Carrier) = univ ∧
      (certifiedGeometry C j).model = .spherical := by
  dsimp only
  let P := standardThreeSphere
  let C := NoCuts.geometricDecomposition P roundSphereGeometry
  let j : Fin C.components.count := ⟨0, C.components.count_pos⟩
  exact ⟨j, whole_prime_of_no_cuts (cutting C) rfl j, rfl⟩

end RicciFlowStacksProject.GeometricPieces
end

/-! # From the metric on an open hyperbolic piece to its quotient group -/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Hyperbolic
open MeasureTheory Set Function
open scoped Manifold ContDiff Bundle ENNReal
open DifferentialGeometry.Hyperbolic (HUpper)
open ProjectiveOrthogonalGroup (PO)
open Riemannian.Topology (UniversalCover SemilocallySimplyConnectedSpace
  manifold_semilocallySimplyConnectedSpace)

namespace RicciFlowStacksProject.GeometricPieces.HyperbolicQuotient

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
private local instance subgroupAction (Γ : Subgroup (PO 3 1)) : MulAction Γ (HUpper 3) :=
  EquivariantMap.subAction (Nat.le_add_left 1 2) Γ

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E₃ N] [IsManifold (𝓡 3) ∞ N]
  [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]

/-- Projection to the specified metric on the open piece is a smooth local isometry,
and two points upstairs have the same image exactly when a deck map joins them. -/
def isometricProjection (g : SmoothRiemannianMetric (𝓡 3) N) (Γ : Subgroup (PO 3 1))
    (e : MulAction.orbitRel.Quotient Γ (HUpper 3) ≃ₜ N) : Prop :=
  let p := e ∘ Quotient.mk (MulAction.orbitRel Γ (HUpper 3))
  IsCoveringMap p ∧ IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p ∧
  (∀ x y, p x = p y ↔ ∃ γ : Γ, γ • x = y) ∧
  ∀ (x : HUpper 3) (v w : TangentSpace (𝓡 3) x),
    g.inner (p x) (mfderiv (𝓡 3) (𝓡 3) p x v) (mfderiv (𝓡 3) (𝓡 3) p x w) =
      Hyperboloid.riemannianMetric.inner ((Hyperboloid.hUpperDiffeomorph 3) x)
        (mfderiv (𝓡 3) (𝓡 3) (Hyperboloid.hUpperDiffeomorph 3) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Hyperboloid.hUpperDiffeomorph 3) x w)

/-- The group acts on curvature-minus-one hyperbolic space, and the projection
from this model measures exactly the metric of the given piece. -/
def quotientPresentation (g : SmoothRiemannianMetric (𝓡 3) N) (o : N)
    (Γ : Subgroup (PO 3 1)) : Prop :=
  DiscreteTopology Γ ∧ IsCancelSMul Γ (HUpper 3) ∧ ProperlyDiscontinuousSMul Γ (HUpper 3) ∧
    Nonempty (FundamentalGroup N o ≃* Γ) ∧ HasFundamentalDomain Γ (PO 3 1) ∧
    covolume Γ (PO 3 1) < ⊤ ∧
    ∃ e : MulAction.orbitRel.Quotient Γ (HUpper 3) ≃ₜ N, isometricProjection g Γ e

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The complete local atlas and finite volume give a discrete, free finite-covolume
group and its marked projection, with no developing map assumed. -/
theorem quotient_of_complete_hyperbolic_piece (G : GC.Geometry.GeometricStructure (𝓡 3) N)
    (model : G.model = .hyperbolic) (o : N) : ∃ Γ, quotientPresentation G.metric o Γ := by
  classical
  let g := G.metric
  have κ : (-1 : ℝ) < 0 := by norm_num
  have sec := (GC.Geometry.hasConstantSectionalCurvature_iff g (-1)).mp
    (GC.Geometry.hasConstantSectionalCurvature_of_hasThurstonAtlas_hyperbolic (model ▸ G.atlas))
  let _ : Inhabited N := ⟨o⟩
  let _ : LocallyPathConnectedSpace E₃ := (𝓡 3).toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace N := ChartedSpace.locallyPathConnectedSpace E₃ N
  let _ : SemilocallySimplyConnectedSpace N := manifold_semilocallySimplyConnectedSpace (I := 𝓡 3)
  let _ : SecondCountableTopology E₃ := ModelWithCorners.secondCountableTopology (𝓡 3)
  let _ : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact E₃ N
  let g₁ := scaleMetric (-(-1 : ℝ)) (neg_pos.mpr κ) g
  let lift := UniversalCover.liftedMetric (I := 𝓡 3) g₁
  have complete : RiemannianMetricComplete lift := UniversalCover.liftedMetric_complete g₁ (G.complete.scaleMetric _ _)
  let _ : IsManifold (𝓡 3) 1 (UniversalCover N) :=
    IsManifold.of_le (I := 𝓡 3) (M := UniversalCover N) (n := ∞) (by decide)
  let _ : TopologicalSpace.MetrizableSpace (UniversalCover N) := Manifold.metrizableSpace (𝓡 3) _
  let _ : T3Space (UniversalCover N) := inferInstance
  let _ : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : UniversalCover N → Type _) := ⟨lift.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E₃ (TangentSpace (𝓡 3) : UniversalCover N → Type _) :=
    ⟨⟨lift.inner, lift.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let _ : EMetricSpace (UniversalCover N) := EMetricSpace.ofRiemannianMetric (𝓡 3) _
  let _ : PseudoEMetricSpace (UniversalCover N) := (EMetricSpace.ofRiemannianMetric (𝓡 3) (UniversalCover N)).toPseudoEMetricSpace
  let _ : CompleteSpace (UniversalCover N) := complete.complete
  let V := TangentSpace (𝓡 3) (UniversalCover.basePoint (X := N))
  let b : OrthonormalBasis (Fin 3) ℝ V := (stdOrthonormalBasis ℝ V).reindex (finCongr finrank_euclideanSpace_fin)
  let frame := b.repr.symm
  let ρ := normalizedUniversalCoverDeckRepresentation g G.complete (-1) κ o sec frame
  let projective := Hyperboloid.projectiveOrthogonalGroupEquiv 2
  let σ := (projective : (Hyperboloid E₃ ≃ᵢ Hyperboloid E₃) →* PO 3 1).comp ρ
  have discrete : IsDiscrete (SetLike.coe σ.range) :=
    (exists_normalizedUniversalCoverThinRegionCharts g G.complete (-1) κ o sec frame).choose
  let _ : DiscreteTopology σ.range := isDiscrete_iff_discreteTopology.mp discrete
  have free := isCancelSMul_projective_range_normalizedUniversalCoverDeckRepresentation
    g G.complete (-1) κ o sec frame
  have inj := projective.injective.comp
    (normalizedUniversalCoverDeckRepresentation_injective g G.complete (-1) κ o sec frame)
  obtain ⟨domain, volume⟩ := hasFundamentalDomain_and_covolume_ne_top_normalized_universal_cover
    g G.complete (-1) κ o sec (G.hyperbolic_finite_volume model) frame
  let e := normalizedUniversalCoverProjectiveQuotientHomeomorph g G.complete (-1) κ o sec frame
  have projection : e ∘ Quotient.mk (MulAction.orbitRel σ.range (HUpper 3)) =
      normalizedUniversalCoverProjection g G.complete (-1) κ o sec frame :=
    funext (normalizedUniversalCoverProjectiveQuotientHomeomorph_apply_mk g G.complete (-1) κ o sec frame)
  refine ⟨σ.range, inferInstance, free,
    OrbifoldCompactness.properlyDiscontinuous_subAction (Nat.le_add_left 1 2) _ discrete,
    ⟨MonoidHom.ofInjective (f := σ) inj⟩, domain, lt_top_iff_ne_top.mpr volume, e, ?_, ?_, ?_, ?_⟩
  · rw [projection]
    exact normalizedUniversalCoverProjection_isCoveringMap g G.complete (-1) κ o sec frame
  · rw [projection]
    exact normalizedUniversalCoverProjection_isLocalDiffeomorph g G.complete (-1) κ o sec frame
  · intro x y
    rw [Function.comp_apply, Function.comp_apply, e.injective.eq_iff, eq_comm, Quotient.eq]
    exact MulAction.mem_orbit_iff
  · intro x v w
    rw [projection, normalizedUniversalCoverProjection_inner g G.complete (-1) κ o sec frame x v w]
    norm_num

end RicciFlowStacksProject.GeometricPieces.HyperbolicQuotient
end

/-! # The deck quotient on the very hyperbolic region of the prime -/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology GC.Endpoint
open RicciFlowStacksProject.GeometricPieces.HyperbolicQuotient
open scoped Manifold ContDiff Topology ENNReal

universe u
namespace RicciFlowStacksProject.GeometricPieces

variable {P : ConnectedClosedOrientedManifold.{u} 3}

private local instance openRegionSigma (C : GeometricDecomposition P) (j : Fin C.components.count) :
    SigmaCompactSpace (region (cutting C) j) := regionSigmaCompact (cutting C) j

private local instance openRegionConnected (C : GeometricDecomposition P) (j : Fin C.components.count) :
    ConnectedSpace (region (cutting C) j) :=
  (pieceChart (cutting C) j).toHomeomorph.connectedSpace_iff.mp (C.components.interior_connected j)

/-- The complete metric on an actual open hyperbolic component of the prime is the
pushdown of the curvature-minus-one metric on hyperbolic space by a discrete lattice.
Any chosen point in the open component gives its own based identification of π₁. -/
theorem hyperbolic_quotient_on_region (C : GeometricDecomposition P) (j : Fin C.components.count)
    (model : chosenModel C j = .hyperbolic) (o : region (cutting C) j) :
    ∃ Γ, quotientPresentation (certifiedGeometry C j).metric o Γ := by
  exact quotient_of_complete_hyperbolic_piece (certifiedGeometry C j) model o

end RicciFlowStacksProject.GeometricPieces
end

/-! # The cutting tori and the complete metrics on the prime itself -/

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology GC.Endpoint Set
open scoped Manifold ContDiff
namespace RicciFlowStacksProject.GeometricPieces
universe u
variable {P : ConnectedClosedOrientedManifold.{u} 3}

local instance readingRegionSigma (C : GeometricDecomposition P) (j : Fin C.components.count) :
    SigmaCompactSpace (region (cutting C) j) := regionSigmaCompact (cutting C) j

/-- The zero section of the signed collar has injective differential in the
prime. The collar coordinate supplies a transverse tangent direction as well. -/
theorem cutting_torus_injective_differential (C : GeometricDecomposition P)
    (i : Fin C.boundary.count) (x : Torus) :
    Function.Injective (mfderiv torusModel (𝓡 3) (C.assembly.torusInPrime C.reconstruction i) x) := by
  let e := C.assembly.primeSeam C.reconstruction i
  have hx : (x, (0:ℝ)) ∈ e.source := by
    rw [show e.source = signedCollarSource from C.assembly.primeSeam_source C.reconstruction i]
    exact ⟨by norm_num, by norm_num⟩
  have hloc : IsLocalDiffeomorphAt signedCollarModel (𝓡 3) ∞ e (x,(0:ℝ)) := ⟨e,hx,Set.eqOn_refl _ _⟩
  have ht : (C.assembly.torusInPrime C.reconstruction i : Torus → P.Carrier) =
      (e : Torus × ℝ → P.Carrier) ∘ (fun t : Torus => (t, (0:ℝ))) :=
    funext (fun t => (C.assembly.primeSeam_zero C.reconstruction i t).symm)
  have hinc : MDifferentiableAt torusModel signedCollarModel (fun t : Torus => (t,(0:ℝ))) x :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  rw [ht, mfderiv_comp x (hloc.contMDiffAt.mdifferentiableAt (by simp)) hinc, mfderiv_prod_left]
  exact (IsDiffImmersionAt.of_mfderiv_isInvertible
    (hloc.isInvertible_mfderiv (by simp))).mfderiv_injective.comp (fun _ _ h => congrArg Prod.fst h)

/-- One spatial point off the cutting tori belongs to exactly one metric region. -/
theorem unique_region_at (C : GeometricDecomposition P) (x : P.Carrier)
    (hx : x ∉ ⋃ k, range (C.assembly.torusInPrime C.reconstruction k)) :
    ∃! j : Fin C.components.count, x ∈ region (cutting C) j := by
  have hall := regions_cover_and_disjoint (cutting C)
  have hy : x ∈ ⋃ j, (region (cutting C) j : Set P.Carrier) := by rw [hall.1]; exact hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  refine ⟨j,hj,fun k hk => ?_⟩
  by_contra h
  exact Set.disjoint_left.mp (hall.2 h) hk hj

/-- Read the embedded tori and complete local model directly in the original
prime. The geometry record includes its metric, its completeness, its local
isometric atlas and finite total volume in the hyperbolic case. -/
def describesPrime (C : GeometricDecomposition P) : Prop :=
  let T := C.assembly.torusInPrime C.reconstruction
  (∀ i, ContMDiff torusModel (𝓡 3) ∞ (T i) ∧ _root_.Topology.IsEmbedding (T i) ∧
    ∀ x, Function.Injective (mfderiv torusModel (𝓡 3) (T i) x) ∧
      Function.Injective (FundamentalGroup.map (T i) x)) ∧
  Pairwise (fun i j => Disjoint (range (T i)) (range (T j))) ∧
  (∀ x ∉ ⋃ i, range (T i), ∃! j : Fin C.components.count, x ∈ region (cutting C) j) ∧
  ∀ j : Fin C.components.count, ∃ g : GC.Geometry.GeometricStructure (𝓡 3) (region (cutting C) j),
    g.model = chosenModel C j ∧ ∀ x ∈ region (cutting C) j,
      connectedComponentIn (⋃ i, range (T i))ᶜ x = (region (cutting C) j : Set P.Carrier)

theorem geometry_of_certificate (C : GeometricDecomposition P) : describesPrime C := by
  refine ⟨fun i => ⟨C.assembly.torusInPrime_smooth C.reconstruction i,
    C.assembly.torusInPrime_isEmbedding C.reconstruction i, fun x =>
      ⟨cutting_torus_injective_differential C i x, C.incompressible i x⟩⟩, ?_,
    unique_region_at C, complete_component C⟩
  intro i j hij
  rw [Set.disjoint_left]
  rintro y ⟨a,rfl⟩ ⟨b,h⟩
  have he : C.boundary.torusMap j b = C.boundary.torusMap i a :=
    C.reconstruction.val.injective h
  exact Set.disjoint_left.mp (C.boundary.torusMap_pairwise_disjoint hij) ⟨a,rfl⟩ ⟨b,he⟩

/-- An oriented connected sum recovers the given manifold, and each prime
in that very list has the embedded geometric decomposition above. -/
theorem read_geometrization_certificate (M : ConnectedClosedOrientedManifold.{u} 3)
    (C : GeometrizationCertificate M) :
    ∃ factors : List (ConnectedClosedOrientedManifold.{u} 3), factors ≠ [] ∧
      (∀ P ∈ factors, IsPrime P) ∧ Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (finiteConnectedSum factors).toClosedOrientedManifold M.toClosedOrientedManifold) ∧
      ∀ P ∈ factors, ∃ D : GeometricDecomposition P, describesPrime D := by
  refine ⟨C.primeData.factors,C.primeData.factors_nonempty,C.primeData.prime,
    ⟨C.primeData.reconstruction⟩,?_⟩
  intro P hP
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hP
  exact ⟨C.geometricFactors i,geometry_of_certificate _⟩

end RicciFlowStacksProject.GeometricPieces
end

/-! # The geometrization conclusion on each open component of the original prime -/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology GC.Endpoint
open RicciFlowStacksProject.GeometricPieces.HyperbolicQuotient
open scoped Manifold ContDiff
universe u
namespace RicciFlowStacksProject.GeometricPieces

private local instance endpointRegionSigma {P : ConnectedClosedOrientedManifold.{u} 3}
    (D : GeometricDecomposition P) (j : Fin D.components.count) :
    SigmaCompactSpace (region (cutting D) j) := regionSigmaCompact (cutting D) j

/-- For this single family of tori, each complementary region has its complete
model metric. On a hyperbolic region the isometric covering and the lattice
can be based at any specified point of that very open subset of the prime. -/
def geometricRegions {P : ConnectedClosedOrientedManifold.{u} 3} (D : GeometricDecomposition P) : Prop :=
  describesPrime D ∧ ∀ (j : Fin D.components.count), chosenModel D j = .hyperbolic →
    ∀ o : region (cutting D) j, ∃ Γ, quotientPresentation (certifiedGeometry D j).metric o Γ

/-- The oriented connected sum of the factors gives the specified manifold.
The cuts, the components off those cuts and their geometric metrics all belong
to the same decomposition of each factor. -/
def isGeometricPrimeSum (M : ConnectedClosedOrientedManifold.{u} 3)
    (factors : List (ConnectedClosedOrientedManifold.{u} 3)) : Prop :=
  factors ≠ [] ∧ (∀ P ∈ factors, IsPrime P) ∧
  Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
    (finiteConnectedSum factors).toClosedOrientedManifold M.toClosedOrientedManifold) ∧
  ∀ P ∈ factors, ∃ D : GeometricDecomposition P, geometricRegions D

/-- Open a construction certificate without losing the factor, the torus family,
or the particular metric for which the hyperbolic covering is an isometry. -/
theorem read_geometric_prime_sum (M : ConnectedClosedOrientedManifold.{u} 3)
    (C : GeometrizationCertificate M) : ∃ factors, isGeometricPrimeSum M factors := by
  obtain ⟨factors, nonempty, prime, reconstruction, pieces⟩ := read_geometrization_certificate M C
  refine ⟨factors, nonempty, prime, reconstruction, ?_⟩
  intro P hP
  obtain ⟨D, hD⟩ := pieces P hP
  exact ⟨D, hD, hyperbolic_quotient_on_region D⟩

end RicciFlowStacksProject.GeometricPieces
end

/-! # The smooth geometrization theorem -/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology GC.Endpoint
open scoped Manifold ContDiff
namespace RicciFlowStacksProject.GeometricPieces
universe u

/-- Every closed connected oriented smooth three-manifold has a geometric
prime decomposition. The caller supplies just the manifold. -/
theorem geometrization_on_open_components (M : ConnectedClosedOrientedManifold.{u} 3) :
    ∃ factors, isGeometricPrimeSum M factors := by
  obtain ⟨C⟩ := GC.Endpoint.geometrization_certificate M
  exact read_geometric_prime_sum M C

end RicciFlowStacksProject.GeometricPieces
end

/-! # A spherical component fills its entire prime -/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology GC.Endpoint
open Set Metric
open scoped Manifold ContDiff
namespace RicciFlowStacksProject.GeometricPieces
universe u
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S³" => sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private local instance sphereRank : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩

section Spherical
variable {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold (𝓡 3) ∞ N]
    [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]

/-- Curvature one gives Ricci curvature twice the metric. Bonnet–Myers
therefore makes a complete spherical component compact in its own topology. -/
theorem spherical_component_compact (G : GC.Geometry.GeometricStructure (𝓡 3) N)
    (model : G.model = .spherical) : CompactSpace N := by
  let : IsManifold (𝓡 3) 1 N := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace N := Manifold.metrizableSpace (𝓡 3) N
  let : T3Space N := inferInstance
  have sec := (GC.Geometry.hasConstantSectionalCurvature_iff G.metric 1).mp
    (GC.Geometry.hasConstantSectionalCurvature_of_hasThurstonAtlas_spherical (model ▸ G.atlas))
  exact Riemannian.BonnetMyers.bonnet_myers_compactSpace_of_complete_metric G.metric G.complete
    (by simp) (show (0:ℝ) < 1 by norm_num) (Curvature.ricciBound_of_sec G.metric 1 sec)

/-- The projection from the unit round sphere has precisely the orbits of its
finite deck group for fibers. Its derivative preserves the metric on N. -/
def sphericalProjection (g : SmoothRiemannianMetric (𝓡 3) N) (p : S³ → N) : Prop :=
  IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p ∧ IsQuotientCoveringMap p (coveringDeckGroup p) ∧
    Finite (coveringDeckGroup p) ∧
    (∀ z w : S³, p z = p w ↔ ∃ γ : coveringDeckGroup p, γ • z = w) ∧
    ∀ (z : S³) (v w : TangentSpace (𝓡 3) z),
      g.inner (p z) (mfderiv (𝓡 3) (𝓡 3) p z v) (mfderiv (𝓡 3) (𝓡 3) p z w) =
        GC.Geometry.sphericalModelMetric.inner z v w

/-- The spherical atlas and completeness alone supply the metric covering. -/
theorem sphere_covers_complete_region (G : GC.Geometry.GeometricStructure (𝓡 3) N)
    (model : G.model = .spherical) : ∃ p : S³ → N, sphericalProjection G.metric p := by
  have sec := (GC.Geometry.hasConstantSectionalCurvature_iff G.metric 1).mp
    (GC.Geometry.hasConstantSectionalCurvature_of_hasThurstonAtlas_spherical (model ▸ G.atlas))
  obtain ⟨p, localMap, cover, metric⟩ := exists_round_sphere_quotient_cover_of_constant_positive_sectional_curvature
    (n := 3) (by decide) (spherical_component_compact G model) inferInstance inferInstance
    (by simp) G.metric 1 (by norm_num) sec
  refine ⟨p, localMap, cover, finite_coveringDeckGroup_of_compactSpace cover.isCoveringMap, ?_, ?_⟩
  · intro z w
    rw [eq_comm, cover.apply_eq_iff_mem_orbit]
    rfl
  · intro z v w
    simpa only [GC.Geometry.sphericalModelMetric, scaleMetric_inner, one_mul] using metric z v w
end Spherical

private local instance sphSigma {P : ConnectedClosedOrientedManifold.{u} 3}
    (D : GeometricDecomposition P) (j : Fin D.components.count) :
    SigmaCompactSpace (region (cutting D) j) := regionSigmaCompact (cutting D) j
private local instance sphConnected {P : ConnectedClosedOrientedManifold.{u} 3}
    (D : GeometricDecomposition P) (j : Fin D.components.count) :
    ConnectedSpace (region (cutting D) j) :=
  (pieceChart (cutting D) j).toHomeomorph.connectedSpace_iff.mp (D.components.interior_connected j)

/-- A compact geometric region in a connected Hausdorff prime is open and
closed. It exhausts the prime, leaving no place for a cutting torus. -/
theorem compact_region_has_no_cuts {P : ConnectedClosedOrientedManifold.{u} 3}
    (D : GC.Topology.TorusDecomposition P) (j : Fin D.components.count)
    (compact : CompactSpace (region D j)) :
    (region D j : Set P.Carrier) = univ ∧ D.boundary.count = 0 ∧ D.components.count = 1 := by
  have closed : IsClosed (region D j : Set P.Carrier) := isCompact_iff_compactSpace.mpr compact |>.isClosed
  have full := IsClopen.eq_univ ⟨closed, (region D j).isOpen⟩ (region_nonempty D j)
  have cuts : D.boundary.count = 0 := by
    by_contra h
    let i : Fin D.boundary.count := ⟨0, Nat.pos_of_ne_zero h⟩
    let T := D.reconstructionAtlas.torusInPrime D.reconstruction
    let a : Torus := (1,1)
    have hx : T i a ∈ (region D j : Set P.Carrier) := by rw [full]; trivial
    have covered : T i a ∈ ⋃ k, (region D k : Set P.Carrier) := Set.mem_iUnion_of_mem j hx
    rw [(regions_cover_and_disjoint D).1] at covered
    exact covered (Set.mem_iUnion_of_mem i ⟨a,rfl⟩)
  exact ⟨full, cuts, one_region_of_no_cuts D cuts⟩

/-- In the decomposition of this prime, a single spherical model forces the
whole prime to be that one open region; the isometric cover uses its metric. -/
theorem spherical_region_fills_prime {P : ConnectedClosedOrientedManifold.{u} 3}
    (D : GeometricDecomposition P) (j : Fin D.components.count) (model : chosenModel D j = .spherical) :
    (region (cutting D) j : Set P.Carrier) = univ ∧ D.boundary.count = 0 ∧ D.components.count = 1 ∧
    ∃ p : S³ → region (cutting D) j, sphericalProjection (certifiedGeometry D j).metric p := by
  let G := certifiedGeometry D j
  obtain ⟨full,cuts,pieces⟩ := compact_region_has_no_cuts (cutting D) j (spherical_component_compact G model)
  exact ⟨full, cuts, pieces, sphere_covers_complete_region G model⟩

end RicciFlowStacksProject.GeometricPieces
end

/-! # The Euclidean covering of a complete flat component, with a chosen origin -/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology GC.Endpoint
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open Bundle Manifold
open scoped Manifold ContDiff
namespace RicciFlowStacksProject.GeometricPieces.FlatCover
universe u
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "I" => (𝓡 3)
local notation "T" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold I ∞ M]
   [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- The origin maps to the chosen mark. The Euclidean inner product is the
pullback of the given metric and every actual deck transformation is an isometry. -/
def euclideanProjection (g : SmoothRiemannianMetric I M) (a : M) (p : T → M) : Prop :=
  p 0 = a ∧ IsLocalDiffeomorph I I ∞ p ∧ IsQuotientCoveringMap p (coveringDeckGroup p) ∧
    (∀ γ : coveringDeckGroup p, Isometry (γ.1 : T → T)) ∧
    ∀ x v w : T, g.inner (p x) (mfderiv I I p x v) (mfderiv I I p x w) = inner ℝ v w

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Vanishing curvature makes the exponential at the chosen point a local
isometry on its entire tangent space. Completeness gives a covering of the
whole connected region, including noncompact pieces. -/
theorem euclidean_covers_complete_region (G : GC.Geometry.GeometricStructure I M)
    (model : G.model = .euclidean) (a : M) : ∃ p : T → M, euclideanProjection G.metric a p := by
  classical
  let g := G.metric
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := inferInstance
  let : CompleteSpace M := G.complete.complete
  have hEnorm : IsMetricNorm g := fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm g x v
  have sec := (GC.Geometry.hasConstantSectionalCurvature_iff g 0).mp
    (GC.Geometry.hasConstantSectionalCurvature_of_hasThurstonAtlas_euclidean (model ▸ G.atlas))
  have hR (x : M) (X Y Z : TangentSpace I x) : riemannOp (LeviCivita g) x X Y Z = 0 := by
    simpa only [zero_smul] using riemannOp_of_rm g x 0 (metricRm_of_sec g x 0 (sec x)) X Y Z
  -- Use orthonormal coordinates for the metric at a in the library's flat exponential construction.
  let F : E → M := fun x => expMapIntrinsic g hEnorm a (show TangentSpace I a from x)
  obtain ⟨hF, hmetricF, hcovF, hsurjF⟩ :=
    flat_expMapIntrinsic_isLocalIsometry_isCoveringMap g hEnorm hR a
  let o := ((stdOrthonormalBasis ℝ (TangentSpace I a)).reindex (finCongr finrank_euclideanSpace_fin)).repr
  let e : E ≃L[ℝ] T := o.toLinearEquiv.toContinuousLinearEquiv
  let p : T → M := F ∘ e.symm
  have hl : IsLocalDiffeomorph 𝓘(ℝ, T) I ∞ p := by
    intro x
    exact (e.symm.toDiffeomorph.isLocalDiffeomorph x).comp I M (hF (e.symm x))
  have hmetric : ∀ (x v w : T), g.inner (p x) (mfderiv 𝓘(ℝ, T) I p x v)
      (mfderiv 𝓘(ℝ, T) I p x w) = inner ℝ v w := by
    intro x v w
    have hD (z : T) : mfderiv 𝓘(ℝ, T) I p x z =
        mfderiv 𝓘(ℝ, E) I F (e.symm x) (e.symm z) := by
      have hc := mfderiv_comp x ((hF.contMDiff (e.symm x)).mdifferentiableAt (by simp))
        ((e.symm.toDiffeomorph.contMDiff x).mdifferentiableAt (by simp))
      rw [e.symm.mfderiv_eq] at hc
      exact congrArg (fun D => D z) hc
    change g.inner (F (e.symm x)) (mfderiv 𝓘(ℝ, T) I p x v)
      (mfderiv 𝓘(ℝ, T) I p x w) = inner ℝ v w
    rw [hD v, hD w, hmetricF]
    exact o.symm.inner_map_map v w
  have p0 : p 0 = a := by
    change F (e.symm 0) = a
    rw [map_zero]
    exact expMapIntrinsic_zero g hEnorm a
  exact ⟨p,p0,hl,isQuotientCoveringMap_coveringDeckGroup (hcovF.comp_homeomorph e.symm.toHomeomorph)
    (hsurjF.comp e.symm.surjective),FlatSurface.deck_isometry_of_metric_derivative g p hl hmetric,hmetric⟩

end RicciFlowStacksProject.GeometricPieces.FlatCover
end

/-! # The product developing map on possibly noncompact complete pieces

The parallel-line proof in `SphericalProductDevelopingMap` is applied with a
sigma-compact open source. The surface factor becomes compact by Bonnet–Myers.
-/
set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff
namespace GC.Geometry.SphericalProduct.OpenPieces
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "CI" => SpatialNeckCylinderModel
local notation "MM2" => DifferentialGeometry.Topology.Morse.MorseModel 2
local notation "MM3" => DifferentialGeometry.Topology.Morse.MorseModel 3
private local instance sphereDimension : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

theorem developing_from_parallel_line (g : SmoothRiemannianMetric (𝓡 3) M)
    (hg : DifferentialGeometry.RiemannianMetricComplete g) (hscal : ∀ x, metricScalarAt g x = 2)
    (S : ContMDiffVectorSubbundle (I := morseModelThree) (F := MM3)
      (V := TangentSpace morseModelThree) (n := (∞ : WithTop ℕ∞)))
    (hS : S.rank = 1)
    (hpar : Connection.IsParallelSubmoduleFamily
      (g.transContinuousLinearEquiv morseEquivThree) S.fiber) :
    ∃ f : SpatialNeckCylinder → M, IsLocalDiffeomorph CI (𝓡 3) ∞ f ∧
      ∀ (x : SpatialNeckCylinder) (v w : TangentSpace CI x),
        g.inner (f x) (mfderiv CI (𝓡 3) f x v) (mfderiv CI (𝓡 3) f x w) =
          sphericalProductModelMetric.inner x v w := by
  let J := morseModelThree
  let gJ := g.transContinuousLinearEquiv morseEquivThree
  let idJ : M ≃ₘ⟮𝓡 3, J⟯ M := ContinuousLinearEquiv.toTransContinuousLinearEquiv (𝓡 3) M
    morseEquivThree
  have hgJ : DifferentialGeometry.RiemannianMetricComplete gJ :=
    DifferentialGeometry.RiemannianMetricComplete.pullbackCross g idJ.symm hg
  let : LocallyPathConnectedSpace E3 := J.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E3 M
  let : Riemannian.Topology.SemilocallySimplyConnectedSpace M :=
    Riemannian.Topology.manifold_semilocallySimplyConnectedSpace (I := J)
  let : Inhabited M := ⟨Classical.choice (inferInstance : Nonempty M)⟩
  obtain ⟨N, topN, csN, mfdN, t2N, σN, h, hconn, hsc, hcompl, F, -, hiso⟩ :=
    exists_global_product_diffeomorph_of_parallel_line (I := J) (M := M) (m := 2) gJ hgJ S hS
      hpar
  let : TopologicalSpace N := topN
  let : ChartedSpace MM2 N := csN
  let : IsManifold 𝓘(ℝ, MM2) ∞ N := mfdN
  let : T2Space N := t2N
  let : SigmaCompactSpace N := σN
  let : ConnectedSpace N := hconn
  let : SimplyConnectedSpace N := hsc
  have hprod : Diffeomorph.pullbackMetricCross (liftedMetric (I := J) gJ) F =
      h.prod (euclideanMetric (E := ℝ)) := by
    apply SmoothRiemannianMetric.ext_inner
    intro z u v
    rw [Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.prod_inner]
    have hflat : (euclideanMetric (E := ℝ)).inner z.2 u.2 v.2 = u.2 * v.2 := by
      change inner ℝ u.2 v.2 = _
      rw [RCLike.inner_apply]
      simp only [conj_trivial]
      ring
    rw [hflat]
    exact hiso z.1 z.2 u.1 v.1 u.2 v.2
  have hdim2 : Module.finrank ℝ MM2 = 2 := by
    simp [DifferentialGeometry.Topology.Morse.MorseModel]
  have hscalN : ∀ y : N, metricScalarAt h y = 2 := by
    intro y
    have h1 := metricScalarAt_productMetric h (euclideanMetric (E := ℝ)) (y, (0 : ℝ))
    have h2 := metricScalarAt_eq_zero_of_finrank_le_one (euclideanMetric (E := ℝ))
      (by simp) (0 : ℝ)
    have h3 := CheegerGromovCompactness.metricScalar_cross (liftedMetric (I := J) gJ) F
      (y, (0 : ℝ))
    rw [hprod] at h3
    have h4 := metricScalarAt_lifted (I := J) gJ (F (y, 0))
    have h5 := metricScalarAt_transContinuousLinearEquiv g morseEquivThree (proj (F (y, 0)))
    have h6 := hscal (proj (F (y, 0)))
    change metricScalarAt (h.prod (euclideanMetric (E := ℝ))) (y, (0 : ℝ)) =
      metricScalarAt h y + metricScalarAt (euclideanMetric (E := ℝ)) (0 : ℝ) at h1
    linarith
  have hsecN : ∀ (x : N) (X Y : TangentSpace 𝓘(ℝ, MM2) x),
      metricRm04StandardAt h x X Y Y X =
        1 * (h.inner x X X * h.inner x Y Y - h.inner x X Y * h.inner x X Y) := by
    intro x X Y
    rw [metricRm04StdAt_eq_scalar_div_two_of_finrank_eq_two h hdim2 x X Y Y X, hscalN,
      h.symm x Y X]
    ring
  have hRic : Riemannian.BonnetMyers.RicciBoundedBelow h
      (((Module.finrank ℝ MM2 : ℝ) - 1) * 1) := by
    intro x v
    rw [ricciTensor_eq_half_metricScalarAt_mul_inner_of_finrank_eq_two h hdim2, hscalN, hdim2]
    norm_num
  let : NeZero (Module.finrank ℝ MM2) := ⟨by rw [hdim2]; norm_num⟩
  let : CompactSpace N := Riemannian.BonnetMyers.bonnet_myers_compactSpace_of_complete_metric h
    hcompl (by rw [hdim2]) one_pos hRic
  obtain ⟨Φ, hΦ⟩ := exists_isometry_round_sphere_of_constant_positive_sectional_curvature
    (I := 𝓘(ℝ, MM2)) (M := N) (n := 2) (by norm_num) hdim2 h 1 one_pos hsecN
  let Φ' : N ≃ₘ⟮𝓘(ℝ, MM2), 𝓡 2⟯ SpatialNeckSphere := Φ
  have hΦ' : Diffeomorph.pullbackMetricCross (roundMetric (E := E3) (n := 2)) Φ' = h := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [Diffeomorph.pullbackMetricCross_inner]
    have hx := hΦ x v w
    rw [one_mul] at hx
    exact hx
  have hround : Diffeomorph.pullbackMetricCross h Φ'.symm = roundMetric (E := E3) (n := 2) :=
    Diffeomorph.pullbackMetricCross_symm_eq_iff.mp hΦ'
  let A : SpatialNeckCylinder ≃ₘ⟮CI, 𝓘(ℝ, MM2).prod 𝓘(ℝ, ℝ)⟯ (N × ℝ) :=
    Φ'.symm.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)
  let Ψ := A.trans F
  have hΨ : Diffeomorph.pullbackMetricCross (liftedMetric (I := J) gJ) Ψ =
      sphericalProductModelMetric := by
    rw [← Diffeomorph.pullbackMetricCross_trans, hprod, Diffeomorph.pullbackMetricCross_prodCongr,
      hround, Diffeomorph.pullbackMetricCross_refl, sphericalProductModelMetric_eq_prod]
  let f : SpatialNeckCylinder → M := fun x => proj (Ψ x)
  have hf0 : IsLocalDiffeomorph CI J ∞ f :=
    isLocalDiffeomorph_comp (proj_localDiffeo (I := J)) Ψ.isLocalDiffeomorph
  have hf : IsLocalDiffeomorph CI (𝓡 3) ∞ f := by
    have hf' := isLocalDiffeomorph_comp idJ.symm.isLocalDiffeomorph hf0
    exact hf'
  refine ⟨f, hf, fun x v w => ?_⟩
  have hcomp : mfderiv CI (𝓡 3) f x =
      (mfderiv J (𝓡 3) (id : M → M) (f x)).comp (mfderiv CI J f x) :=
    mfderiv_comp x (idJ.symm.mdifferentiable (by simp) (f x)) ((hf0 x).mdifferentiableAt (by simp))
  have hcompΨ : mfderiv CI J f x =
      (mfderiv J J (proj : Riemannian.Topology.UniversalCover M → M) (Ψ x)).comp
        (mfderiv CI J Ψ x) :=
    mfderiv_comp x (hasMFDerivAt_proj (I := J) (Ψ x)).mdifferentiableAt
      (Ψ.mdifferentiable (by simp) x)
  rw [(hasMFDerivAt_proj (I := J) (Ψ x)).mfderiv] at hcompΨ
  rw [hcomp, DifferentialGeometry.Manifold.mfderiv_id_transContinuousLinearEquiv]
  have hJ := SmoothRiemannianMetric.transContinuousLinearEquiv_inner g morseEquivThree (f x)
    (mfderiv CI J f x v) (mfderiv CI J f x w)
  change g.inner (f x) (morseEquivThree.symm (mfderiv CI J f x v))
    (morseEquivThree.symm (mfderiv CI J f x w)) = _
  rw [← hJ, hcompΨ, ← hΨ, Diffeomorph.pullbackMetricCross_inner]
  rfl

omit [SigmaCompactSpace M] [ConnectedSpace M] in
theorem scalar_from_local_products (g : SmoothRiemannianMetric (𝓡 3) M)
    (hA : GC.Geometry.ModelAtlas g sphericalProductModelMetric) (x : M) :
    metricScalarAt g x = 2 := by
  obtain ⟨e, hx, he⟩ := hA x
  let O : TopologicalSpace.Opens SpatialNeckCylinder := ⟨e.source, e.open_source⟩
  let Phi : O → M := fun y => e y
  have hPhi : IsLocalDiffeomorph CI (𝓡 3) ∞ Phi :=
    isLocalDiffeomorph_restrict_open O (fun y => ⟨e, y.2, Set.eqOn_refl _ _⟩)
  have hpull : localPullMetric g Phi hPhi = sphericalProductModelMetric.restrictOpen O := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [localPullMetric_inner, SmoothRiemannianMetric.restrictOpen_inner]
    rw [show Phi = fun y : O => e (y : SpatialNeckCylinder) from rfl,
      DifferentialGeometry.mfderiv_restrict_open]
    exact he y y.2 v w
  have hy : e.symm x ∈ e.source := e.map_target hx
  have hex : e (e.symm x) = x := e.right_inv hx
  have h1 := metricScalarAt_localPull g Phi hPhi ⟨e.symm x, hy⟩
  rw [hpull, CheegerGromovCompactness.metricScalarAt_restrictOpen] at h1
  change _ = metricScalarAt g (e (e.symm x)) at h1
  rw [hex] at h1
  rw [← h1]
  exact metricScalarAt_sphericalProductModelMetric _

theorem developing_from_local_products (g : SmoothRiemannianMetric (𝓡 3) M)
    (hg : DifferentialGeometry.RiemannianMetricComplete g)
    (hA : GC.Geometry.ModelAtlas g sphericalProductModelMetric) :
    ∃ f : SpatialNeckCylinder → M, IsLocalDiffeomorph CI (𝓡 3) ∞ f ∧
      ∀ (x : SpatialNeckCylinder) (v w : TangentSpace CI x),
        g.inner (f x) (mfderiv CI (𝓡 3) f x v) (mfderiv CI (𝓡 3) f x w) =
          sphericalProductModelMetric.inner x v w := by
  let idJ : M ≃ₘ⟮𝓡 3, morseModelThree⟯ M :=
    ContinuousLinearEquiv.toTransContinuousLinearEquiv (𝓡 3) M morseEquivThree
  have hAJ : GC.Geometry.ModelAtlas (g.transContinuousLinearEquiv morseEquivThree)
      sphericalProductModelMetric := hA.pullback idJ.symm
  let : NeZero (Module.finrank ℝ MM3) :=
    ⟨by simp [DifferentialGeometry.Topology.Morse.MorseModel]⟩
  exact developing_from_parallel_line g hg (scalar_from_local_products g hA)
    (ricciLine _ hAJ) rfl (isParallelSubmoduleFamily_ricciLine _ hAJ)



/-- The complete open product region is covered by the entire round cylinder,
with deck orbits as fibers and with the original metric as quotient metric. -/
theorem cylinder_covers_complete_region (G : GC.Geometry.GeometricStructure (𝓡 3) M)
    (model : G.model = .sphericalProduct) :
    ∃ p : SpatialNeckCylinder → M, IsQuotientCoveringMap p (coveringDeckGroup p) ∧
      IsLocalDiffeomorph CI (𝓡 3) ∞ p ∧ ∀ (x : SpatialNeckCylinder) (v w : TangentSpace CI x),
      G.metric.inner (p x) (mfderiv CI (𝓡 3) p x v) (mfderiv CI (𝓡 3) p x w) =
        sphericalProductModelMetric.inner x v w := by
  have atlas : GC.Geometry.HasThurstonAtlas G.metric .sphericalProduct := model ▸ G.atlas
  obtain ⟨p, localMap, metric⟩ := developing_from_local_products G.metric G.complete atlas
  obtain ⟨cover, onto⟩ := isCoveringMap_of_developing G.metric localMap metric
  let : SimplyConnectedSpace SpatialNeckCylinder := DifferentialGeometry.Topology.simplyConnectedSpace_sphereTwo_prod_real
  let : LocallyPathConnectedSpace SpatialNeckSphere := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) SpatialNeckSphere
  let : LocallyPathConnectedSpace SpatialNeckCylinder := inferInstanceAs (LocallyPathConnectedSpace (SpatialNeckSphere × ℝ))
  exact ⟨p, isQuotientCoveringMap_coveringDeckGroup cover onto, localMap, metric⟩
end GC.Geometry.SphericalProduct.OpenPieces
end

/-! # Four global metric coverings, on the very regions that geometrization supplies -/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology GC.Endpoint
open GC.Geometry.SphericalProduct DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff
namespace RicciFlowStacksProject.GeometricPieces
universe u
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "CI" => SpatialNeckCylinderModel
variable {P : ConnectedClosedOrientedManifold.{u} 3}

private local instance regionCC (D : GeometricDecomposition P) (j : Fin D.components.count) :
    ConnectedSpace (region (cutting D) j) :=
  (pieceChart (cutting D) j).toHomeomorph.connectedSpace_iff.mp (D.components.interior_connected j)
private local instance regionSC (D : GeometricDecomposition P) (j : Fin D.components.count) :
    SigmaCompactSpace (region (cutting D) j) := regionSigmaCompact (cutting D) j

/-- On the selected Euclidean piece the specified point is the image of zero. -/
theorem euclidean_region_at_mark (D : GeometricDecomposition P) (j : Fin D.components.count)
    (model : chosenModel D j = .euclidean) (a : region (cutting D) j) :
    ∃ p : E → region (cutting D) j, FlatCover.euclideanProjection (certifiedGeometry D j).metric a p := by
  exact FlatCover.euclidean_covers_complete_region (certifiedGeometry D j) model a

/-- A cylinder projection preserving the given metric. Its fibers are the
orbits of a free group of product isometries. On an oriented piece a reversal
of the line direction accompanies a reversal of the sphere. -/
def productProjection {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold (𝓡 3) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 3) N) (p : SpatialNeckCylinder → N) : Prop :=
  IsQuotientCoveringMap p (coveringDeckGroup p) ∧ IsLocalDiffeomorph CI (𝓡 3) ∞ p ∧
  (∀ (x : SpatialNeckCylinder) (v w : TangentSpace CI x),
    g.inner (p x) (mfderiv CI (𝓡 3) p x v) (mfderiv CI (𝓡 3) p x w) =
      GC.Geometry.sphericalProductModelMetric.inner x v w) ∧
  ∃ Γ : Subgroup CylinderIsometry,
    (∀ a b, p a = p b ↔ ∃ γ ∈ Γ, cylinderAct γ a = b) ∧
    (∀ γ ∈ Γ, γ ≠ 1 → ∀ z, cylinderAct γ z ≠ z) ∧
    (∀ γ ∈ Γ, LinearMap.det (γ.1.toLinearEquiv : E →ₗ[ℝ] E) = lineSign γ.2) ∧
    ∀ R : ℝ, {γ : CylinderIsometry | γ ∈ Γ ∧ |γ.2 0| ≤ R}.Finite

/-- Read the isometric product quotient on the actual complementary component. -/
theorem product_region_quotient (D : GeometricDecomposition P) (j : Fin D.components.count)
    (model : chosenModel D j = .sphericalProduct) :
    ∃ p : SpatialNeckCylinder → region (cutting D) j, productProjection (certifiedGeometry D j).metric p := by
  let G := certifiedGeometry D j
  obtain ⟨p,cover,localMap,metric⟩ := OpenPieces.cylinder_covers_complete_region G model
  let Γ := developingDeckGroup p
  have free := developingDeckGroup_free cover.isCoveringMap
  have fibers (a b) : p a = p b ↔ ∃ γ ∈ Γ, cylinderAct γ a = b := by
    constructor
    · exact exists_deck_of_eq G.metric localMap metric cover.isCoveringMap
    · rintro ⟨γ,hγ,rfl⟩
      exact (hγ a).symm
  let q : CylinderQuotientPresentation Γ (region (cutting D) j) :=
    ⟨p,localMap,cover.surjective,fibers⟩
  exact ⟨p,cover,localMap,metric,Γ,fibers,free,
    fun γ hγ => det_eq_lineSign_of_comp_eq localMap (P.orientation.restrictOpen _) γ hγ,
    q.discrete free⟩

/-- These are statements about one family of regions and its original metrics. -/
def elementaryRegionCovers (D : GeometricDecomposition P) : Prop :=
  ∀ j : Fin D.components.count,
    (chosenModel D j = .spherical →
      (region (cutting D) j : Set P.Carrier) = Set.univ ∧ D.boundary.count = 0 ∧ D.components.count = 1 ∧
      ∃ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → region (cutting D) j, sphericalProjection (certifiedGeometry D j).metric p) ∧
    (chosenModel D j = .euclidean → ∀ a : region (cutting D) j, ∃ p : E → region (cutting D) j, FlatCover.euclideanProjection (certifiedGeometry D j).metric a p) ∧
    (chosenModel D j = .sphericalProduct → ∃ p : SpatialNeckCylinder → region (cutting D) j, productProjection (certifiedGeometry D j).metric p)

/-- In addition to all eight local metric atlases, four model labels now have
explicit global covers of the same regions, with the same metrics. -/
theorem geometrization_four_coverings (M : ConnectedClosedOrientedManifold.{u} 3) :
    ∃ factors : List (ConnectedClosedOrientedManifold.{u} 3), factors ≠ [] ∧
      (∀ P ∈ factors, IsPrime P) ∧ Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (finiteConnectedSum factors).toClosedOrientedManifold M.toClosedOrientedManifold) ∧
      ∀ P ∈ factors, ∃ D : GeometricDecomposition P, geometricRegions D ∧ elementaryRegionCovers D := by
  obtain ⟨factors,nonempty,prime,reconstruction,pieces⟩ := geometrization_on_open_components M
  refine ⟨factors,nonempty,prime,reconstruction,?_⟩
  intro P hP
  obtain ⟨D,hD⟩ := pieces P hP
  exact ⟨D,hD,fun j => ⟨spherical_region_fills_prime D j,euclidean_region_at_mark D j,
    product_region_quotient D j⟩⟩

end RicciFlowStacksProject.GeometricPieces
end

#print axioms RicciFlowStacksProject.GeometricPieces.geometrization_four_coverings
#print axioms RicciFlowStacksProject.GeometricPieces.spherical_region_fills_prime
#print axioms RicciFlowStacksProject.GeometricPieces.compact_region_has_no_cuts
#print axioms RicciFlowStacksProject.GeometricPieces.sphere_covers_complete_region
#print axioms RicciFlowStacksProject.GeometricPieces.euclidean_region_at_mark
#print axioms RicciFlowStacksProject.GeometricPieces.FlatCover.euclidean_covers_complete_region
#print axioms RicciFlowStacksProject.GeometricPieces.product_region_quotient
#print axioms RicciFlowStacksProject.GeometricPieces.hyperbolic_quotient_on_region
#print axioms RicciFlowStacksProject.GeometricPieces.geometrization_on_open_components
#print axioms GC.Geometry.SphericalProduct.OpenPieces.developing_from_parallel_line
#print axioms GC.Geometry.SphericalProduct.OpenPieces.developing_from_local_products
#print axioms GC.Geometry.SphericalProduct.OpenPieces.cylinder_covers_complete_region
