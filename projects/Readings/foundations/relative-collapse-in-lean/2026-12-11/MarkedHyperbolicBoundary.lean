/- The marked torus subgroup and the actual compact hyperbolic component.
Reuses the documented compact-hyperbolic obstruction and the torus map realization at the paper pin. -/
import DifferentialGeometry.Geometry.Hyperbolic.HaarCovolume
import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps.Correspondence
import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps.PeripheralGroups
import DifferentialGeometry.Geometry.Hyperbolic.ProjectionMetric
import DifferentialGeometry.Geometry.Hyperbolic.ProjectiveDeckGroup
import DifferentialGeometry.Geometry.Hyperbolic.ProjectiveQuotient
import DifferentialGeometry.Geometry.Hyperbolic.ThinRegionCharts
import DifferentialGeometry.Geometry.Thurston.ConstantCurvatureAtlas
import DifferentialGeometry.Geometry.Thurston.HyperbolicPieceCover
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.NoCuts
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusDecompositionPresentation
import DifferentialGeometry.Topology.ThreeManifold.TorusCut.Coverage
import DifferentialGeometry.Topology.ThreeManifold.TorusCut.TorusCylinder
import Mathlib.LinearAlgebra.Pi
import DifferentialGeometry.Topology.Homotopy.SquareFilling
import DifferentialGeometry.Topology.FundamentalGroup.CircleLoopGenerator
import DifferentialGeometry.Topology.FundamentalGroup.BasedMapComposition
import DifferentialGeometry.Topology.FundamentalGroup.TorusMapDegree
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Refinement
/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/

/-! # From the complete metric on the open region to the deck group and its cusps -/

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

/-! # Lifting the two generators of an incompressible torus -/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Hyperbolic
open DifferentialGeometry.HyperbolicBoundary DifferentialGeometry.Horospherical
open DifferentialGeometry.BusemannCocycle
open Function Set
open scoped Manifold ContDiff
open ProjectiveOrthogonalGroup (PO)

namespace RicciFlowStacksProject.GeometricPieces.HyperbolicQuotient

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
private local instance peripheralAction (Γ : Subgroup (PO 3 1)) : MulAction Γ (HUpper 3) :=
  EquivariantMap.subAction (Nat.le_add_left 1 2) Γ

/-- The projection of the quotient determines the group identification at a chosen
point. Its inverse action on a chosen lift is the endpoint of the lifted loop. -/
theorem marked_monodromy {N : Type*} [TopologicalSpace N]
    (Γ : Subgroup (PO 3 1)) [IsCancelSMul Γ (HUpper 3)] [ProperlyDiscontinuousSMul Γ (HUpper 3)]
    (e : MulAction.orbitRel.Quotient Γ (HUpper 3) ≃ₜ N) (o : N) :
    let p := e ∘ Quotient.mk (MulAction.orbitRel Γ (HUpper 3))
    ∃ (cover : IsQuotientCoveringMap p Γ) (z : p ⁻¹' {o}) (hol : FundamentalGroup N o ≃* Γ),
      ∀ a, (hol a)⁻¹ • (z : HUpper 3) = cover.isCoveringMap.monodromy a z := by
  let _ : ContinuousConstSMul Γ (HUpper 3) :=
    ⟨fun a => (HyperbolicAction.contMDiff_po_smul 2 ∞ (a : PO 3 1)).continuous⟩
  have : ContractibleSpace (HUpper 3) :=
    ((Hyperboloid.hUpperIsometryEquiv 3).toHomeomorph.trans Hyperboloid.spaceHomeomorph).contractibleSpace
  let cover := (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := Γ) (E := HUpper 3)).homeomorph_comp e
  obtain ⟨z,hz⟩ := cover.surjective o
  let point : (e ∘ Quotient.mk (MulAction.orbitRel Γ (HUpper 3))) ⁻¹' {o} := ⟨z,hz⟩
  let hol := (cover.fundamentalGroupEquiv point).trans (MulEquiv.inv' Γ).symm
  exact ⟨cover, point, hol, fun a => by
    simp only [hol, MulEquiv.trans_apply, MulEquiv.inv'_symm_apply, Function.comp_apply, inv_inv]
    exact
      (cover.unop_fundamentalGroupToMulOpposite_smul (e := point) (γ := a))⟩

private def torusCoordinates :
    FundamentalGroup GC.Topology.Torus (1,1) ≃* Multiplicative (Fin 2 → ℤ) :=
  (GC.Topology.torusFundamentalGroup.trans (MulEquiv.prodMultiplicative ℤ ℤ).symm).trans
    (LinearEquiv.finTwoArrow ℤ ℤ).toAddEquiv.toMultiplicative.symm

/-- A rank-two torus group in a discrete hyperbolic group fixes a unique common ideal
point. Every nonidentity element fixes exactly this point, and all preserve its
horospheres. The two periods can generate a proper sublattice of the full stabilizer. -/
theorem torus_fixes_one_ideal_point (Γ : Subgroup (PO 3 1)) (disc : IsDiscrete (Γ : Set (PO 3 1)))
    (j : FundamentalGroup GC.Topology.Torus (1,1) →* Γ) (injective : Injective j) :
    ∃ ξ : BoundaryH 3,
      (∀ a, (poBoundaryMulAction (by decide : 1 ≤ 3)).smul (j a : PO 3 1) ξ = ξ ∧
        poConfFactor (by decide : 1 ≤ 3) (j a : PO 3 1) ξ = 1) ∧
      ∀ a, a ≠ 1 → ∀ η : BoundaryH 3,
        (poBoundaryMulAction (by decide : 1 ≤ 3)).smul (j a : PO 3 1) η = η → η = ξ := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let L := Submodule.span ℤ (range b)
  let lattice := (b.restrictScalars ℤ).equivFun.toAddEquiv.toMultiplicative
  let rep := Γ.subtype.comp j
  have inj : Injective rep := Γ.subtype_injective.comp injective
  let A := rep.range
  have subset : A ≤ Γ := by
    rintro _ ⟨a,rfl⟩
    exact (j a).property
  let toImage := MonoidHom.ofInjective (f := rep) inj
  let periods : Multiplicative L ≃* A := (lattice.trans torusCoordinates.symm).trans toImage
  obtain ⟨ξ, fixed, only⟩ := PeripheralGroups.parabolic_of_translation_lattice_iso
    (by decide : 2 ≤ 2) (by decide : 1 ≤ 3) L A (disc.mono subset) periods
  refine ⟨ξ, fun a => fixed (toImage a), fun a ha => only (toImage a) ?_⟩
  exact fun eq => ha (toImage.injective (eq.trans toImage.map_one.symm))

/-- Every nontrivial torus loop acts parabolically, so the common fixed point is
an actual cusp center of the ambient group. -/
theorem torus_cusp_center (Γ : Subgroup (PO 3 1)) (disc : IsDiscrete (Γ : Set (PO 3 1)))
    (j : FundamentalGroup GC.Topology.Torus (1,1) →* Γ) (inj : Injective j) :
    ∃ ξ : BoundaryH 3, CuspCorrespondence.IsCuspCenter (by decide) Γ ξ ∧
      (∀ a, a ≠ 1 → ParabolicRegions.IsParabolicAt (by decide) (j a : PO 3 1) ξ) ∧
      ∀ a, poConfFactor (by decide : 1 ≤ 3) (j a : PO 3 1) ξ = 1 := by
  obtain ⟨ξ, fixed, unique⟩ := torus_fixes_one_ideal_point Γ disc j inj
  have para (a) (ha : a ≠ 1) : ParabolicRegions.IsParabolicAt (by decide) (j a : PO 3 1) ξ := by
    refine ⟨?_, (fixed a).1, unique a ha⟩
    intro fin
    have finΓ := (Γ.subtype_injective.isOfFinOrder_iff (f := Γ.subtype)).mp fin
    have finT := (inj.isOfFinOrder_iff (f := j)).mp finΓ
    have unit := (torusCoordinates.toMonoidHom.isOfFinOrder finT).eq_one'
    exact ha (torusCoordinates.injective (unit.trans torusCoordinates.map_one.symm))
  let a := torusCoordinates.symm (Multiplicative.ofAdd (fun _ : Fin 2 => (1 : ℤ)))
  have ne : a ≠ 1 := by
    intro h
    have eq := congrArg torusCoordinates h
    simp only [a, MulEquiv.apply_symm_apply, map_one] at eq
    exact (by decide : (1 : ℤ) ≠ 0) (congrArg (fun v => (Multiplicative.toAdd v) 0) eq)
  exact ⟨ξ, ⟨j a, para a ne⟩, para, fun a => (fixed a).2⟩

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E₃ N] [IsManifold (𝓡 3) ∞ N]
  [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]

/-- The given torus map determines a single cusp of the isometric covering. Its
action is read by lifting the loops of that map from the marked lift. -/
theorem cusp_of_injective_torus (G : GC.Geometry.GeometricStructure (𝓡 3) N)
    (model : G.model = .hyperbolic) (f : C(GC.Topology.Torus,N))
    (inj : Injective (FundamentalGroup.map f (1,1))) :
    ∃ (Γ : Subgroup (PO 3 1)), DiscreteTopology Γ ∧ MeasureTheory.covolume Γ (PO 3 1) < ⊤ ∧
      ∃ (e : MulAction.orbitRel.Quotient Γ (HUpper 3) ≃ₜ N), isometricProjection G.metric Γ e ∧
        let p := e ∘ Quotient.mk (MulAction.orbitRel Γ (HUpper 3))
        ∃ (cover : IsQuotientCoveringMap p Γ) (z : p ⁻¹' {f (1,1)})
          (hol : FundamentalGroup N (f (1,1)) ≃* Γ) (ξ : BoundaryH 3),
          (∀ a, (hol a)⁻¹ • (z : HUpper 3) = cover.isCoveringMap.monodromy a z) ∧
          CuspCorrespondence.IsCuspCenter (by decide) Γ ξ ∧
          ∀ a, a ≠ 1 → ParabolicRegions.IsParabolicAt (by decide)
            (hol (FundamentalGroup.map f (1,1) a) : PO 3 1) ξ := by
  obtain ⟨Γ, disc, free, proper, _, _, vol, e, metric⟩ :=
    quotient_of_complete_hyperbolic_piece G model (f (1,1))
  let _ := free
  let _ := proper
  obtain ⟨cover, z, hol, lift⟩ := marked_monodromy Γ e (f (1,1))
  let j := hol.toMonoidHom.comp (FundamentalGroup.map f (1,1))
  obtain ⟨ξ, center, para, _⟩ := torus_cusp_center Γ (isDiscrete_iff_discreteTopology.mpr disc) j
    (hol.injective.comp inj)
  exact ⟨Γ, disc, vol, e, metric, cover, z, hol, ξ, lift, center, para⟩

end RicciFlowStacksProject.GeometricPieces.HyperbolicQuotient

end

/-! # Exact displacement along a ray toward a cusp -/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Hyperbolic DifferentialGeometry.HyperbolicBoundary
open DifferentialGeometry.BusemannCocycle DifferentialGeometry.AsymptoticRays
open ProjectiveOrthogonalGroup (PO)

namespace RicciFlowStacksProject.GeometricPieces.HyperbolicQuotient

/-- Along a ray to a parabolic fixed point the hyperbolic sine of the half
displacement has an exact exponential law in curvature minus one. -/
theorem half_displacement_along_ray (g : PO 3 1) (ξ : BoundaryH 3)
    (para : ParabolicRegions.IsParabolicAt (by decide) g ξ) (z : HUpper 3) (s : ℝ) :
    let d (x : HUpper 3) := dist ((HyperbolicAction.poMulAction (by decide : 1 ≤ 3)).smul g x) x
    Real.sinh (d (rayTo z ξ s) / 2) = Real.exp (-s) * Real.sinh (d z / 2) := by
  dsimp only
  let d (x : HUpper 3) := dist ((HyperbolicAction.poMulAction (by decide : 1 ≤ 3)).smul g x) x
  change Real.sinh (d (rayTo z ξ s) / 2) = Real.exp (-s) * Real.sinh (d z / 2)
  have identity (x : ℝ) : Real.cosh x - 1 = 2 * Real.sinh (x/2)^2 := by
    calc Real.cosh x - 1 = Real.cosh (2*(x/2)) - 1 := by ring_nf
         _ = _ := by rw [Real.cosh_two_mul, Real.cosh_sq]; ring
  have law : Real.cosh (d (rayTo z ξ s)) - 1 = (Real.cosh (d z) - 1) * Real.exp (-(2*s)) :=
    ParabolicRegions.cosh_displacement_rayTo_sub_one _ g ξ para.fix para.scale_one z s
  have expEq : Real.exp (-(2*s)) = Real.exp (-s)^2 := by rw [sq, ← Real.exp_add]; congr 1; ring
  rw [identity, identity, expEq] at law
  have nonneg (x : HUpper 3) : 0 ≤ Real.sinh (d x/2) := Real.sinh_nonneg_iff.mpr (by
    exact div_nonneg dist_nonneg (by norm_num))
  exact (sq_eq_sq₀ (nonneg _) (mul_nonneg (Real.exp_pos _).le (nonneg _))).mp (by
    nlinarith only [law])

/-- Moving outward by log 2 halves sinh(d/2), for the actual distance d between
the two lifts at that level. -/
theorem half_displacement_after_log_two (g : PO 3 1) (ξ : BoundaryH 3)
    (para : ParabolicRegions.IsParabolicAt (by decide) g ξ) (z : HUpper 3) :
    let d (x : HUpper 3) := dist ((HyperbolicAction.poMulAction (by decide : 1 ≤ 3)).smul g x) x
    Real.sinh (d (rayTo z ξ (Real.log 2)) / 2) = Real.sinh (d z / 2) / 2 := by
  dsimp only
  have h := half_displacement_along_ray g ξ para z (Real.log 2)
  dsimp only at h
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
  rw [h]
  ring

end RicciFlowStacksProject.GeometricPieces.HyperbolicQuotient

end

/-! # Why a closed hyperbolic manifold contains no π₁-injective torus -/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Hyperbolic
open DifferentialGeometry.HyperbolicBoundary DifferentialGeometry.Horospherical
open DifferentialGeometry.BusemannCocycle DifferentialGeometry.AsymptoticRays
open Function Set Filter
open scoped Manifold ContDiff Topology
open ProjectiveOrthogonalGroup (PO)

namespace RicciFlowStacksProject.GeometricPieces.HyperbolicQuotient

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
private local instance closedAction (Γ : Subgroup (PO 3 1)) : MulAction Γ (HUpper 3) :=
  EquivariantMap.subAction (Nat.le_add_left 1 2) Γ

/-- A compact quotient of an isometric covering action admits a single positive
lower bound for the displacement of every nonidentity deck map at every lift. -/
theorem uniform_deck_displacement {E X G : Type*} [MetricSpace E] [TopologicalSpace X]
    [CompactSpace X] [Group G] [MulAction G E] {p : E → X}
    (cover : IsQuotientCoveringMap p G) (iso : ∀ g : G, Isometry (g • · : E → E)) :
    ∃ d : ℝ, 0 < d ∧ ∀ (x : E) (g : G), g ≠ 1 → d ≤ dist (g • x) x := by
  classical
  have localBall (z : E) : ∃ r : ℝ, 0 < r ∧ ∀ g : G,
      ((g • ·) '' Metric.ball z (2*r) ∩ Metric.ball z (2*r)).Nonempty → g = 1 := by
    obtain ⟨U, hU, dis⟩ := cover.disjoint z
    obtain ⟨s, hs, sub⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨s/2, by positivity, ?_⟩
    intro g tg
    obtain ⟨y, ⟨w, hw, hwy⟩, hy⟩ := tg
    rw [show 2 * (s/2) = s by ring] at hw hy
    exact dis g ⟨y, ⟨w, sub hw, hwy⟩, sub hy⟩
  choose r positive disjoint using localBall
  let V (z : E) := p '' Metric.ball z (r z)
  have covers : univ ⊆ ⋃ z, V z := by
    intro x _
    obtain ⟨z,rfl⟩ := cover.surjective x
    exact mem_iUnion.mpr ⟨z,z,Metric.mem_ball_self (positive z),rfl⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V
    (fun _ => cover.isCoveringMap.isOpenMap _ Metric.isOpen_ball) covers
  have finiteMin (t : Finset E) : ∃ d : ℝ, 0 < d ∧ ∀ z ∈ t, d ≤ r z := by
    induction t using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | insert z t _ ih =>
      obtain ⟨d, hd, lower⟩ := ih
      exact ⟨min d (r z), lt_min hd (positive z), fun w hw => by
        rcases Finset.mem_insert.mp hw with rfl | ht
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (lower w ht)⟩
  obtain ⟨d, hd, lower⟩ := finiteMin s
  refine ⟨d, hd, fun x g hg => le_of_not_gt fun short => ?_⟩
  obtain ⟨z,hz,hx⟩ := mem_iUnion₂.mp (hs (mem_univ (p x)))
  obtain ⟨y,hy,eq⟩ := hx
  obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.mp (cover.apply_eq_iff_mem_orbit.mp eq)
  have near : dist (a • (g • x)) y < r z := by
    rw [← ha, (iso a).dist_eq]
    exact short.trans_le (lower z hz)
  have hy' : y ∈ Metric.ball z (2 * r z) := by
    apply lt_trans (Metric.mem_ball.mp hy)
    linarith [positive z]
  have endIn : a • (g • x) ∈ Metric.ball z (2 * r z) := by
    apply lt_of_le_of_lt (dist_triangle _ y z)
    linarith [Metric.mem_ball.mp hy]
  have trivial := disjoint z (a * g * a⁻¹)
    ⟨a • (g • x), ⟨y, hy', by rw [← ha]; simp [mul_smul]⟩, endIn⟩
  exact hg (by simpa [mul_assoc] using congrArg (fun v => a⁻¹ * v * a) trivial)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E₃ N] [IsManifold (𝓡 3) ∞ N]
  [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]

/-- The lifts of the two coordinate loops become simultaneously short on every
ray to their common parabolic center, at any prescribed positive scale. -/
theorem short_on_one_ray (ξ : BoundaryH 3) (a b : PO 3 1)
    (ha : ParabolicRegions.IsParabolicAt (by decide) a ξ)
    (hb : ParabolicRegions.IsParabolicAt (by decide) b ξ)
    (z : HUpper 3) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop,
      dist ((HyperbolicAction.poMulAction (by decide : 1 ≤ 3)).smul a (rayTo z ξ t)) (rayTo z ξ t) < ε ∧
      dist ((HyperbolicAction.poMulAction (by decide : 1 ≤ 3)).smul b (rayTo z ξ t)) (rayTo z ξ t) < ε := by
  exact ((ParabolicRegions.tendsto_displacement_rayTo _ a ξ ha.fix ha.scale_one z).eventually
    (Iio_mem_nhds hε)).and ((ParabolicRegions.tendsto_displacement_rayTo _ b ξ hb.fix hb.scale_one z).eventually
    (Iio_mem_nhds hε))

/-- A π₁-injective torus map forces a complete finite-volume hyperbolic target to
be noncompact. In particular any torus map into a closed hyperbolic three-manifold
has a nontrivial loop in the kernel of its induced map. -/
theorem compact_hyperbolic_has_no_injective_torus [CompactSpace N]
    (G : GC.Geometry.GeometricStructure (𝓡 3) N) (model : G.model = .hyperbolic)
    (f : C(GC.Topology.Torus,N)) : ¬Injective (FundamentalGroup.map f (1,1)) := by
  intro inj
  obtain ⟨Γ, _, _, e, _, cover, z, hol, ξ, _, center, _⟩ :=
    cusp_of_injective_torus G model f inj
  obtain ⟨d,hd,lower⟩ := uniform_deck_displacement cover
    (fun a : Γ => Isometry.of_dist_eq (HyperbolicAction.po_dist_smul _ (a : PO 3 1)))
  obtain ⟨g, para⟩ := center
  have ne : g ≠ 1 := fun h => para.ne_one (by rw [h]; rfl)
  have tending := ParabolicRegions.tendsto_displacement_rayTo _ _ ξ para.fix para.scale_one (z : HUpper 3)
  obtain ⟨t, ht⟩ := (tending.eventually (Iio_mem_nhds hd)).exists
  exact (not_lt_of_ge (lower (rayTo (z : HUpper 3) ξ t) g ne)) ht

end RicciFlowStacksProject.GeometricPieces.HyperbolicQuotient

end

/-! # A closed hyperbolic prime has only the empty torus family -/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology GC.Endpoint Set
open scoped Manifold ContDiff

namespace RicciFlowStacksProject.GeometricPieces

variable {P : ConnectedClosedOrientedManifold 3}

/-- Any incompressible torus decomposition of a prime carrying a complete
hyperbolic metric has zero cutting tori and one region, the whole prime. -/
theorem closed_hyperbolic_prime_has_one_region
    (G : GC.Geometry.GeometricStructure (𝓡 3) P.Carrier) (hyp : G.model = .hyperbolic)
    (D : GC.Topology.TorusDecomposition P) (inj : D.reconstructionAtlas.Incompressible D.reconstruction) :
    D.boundary.count = 0 ∧ D.components.count = 1 ∧ ∀ j, (region D j : Set P.Carrier) = univ := by
  have empty : D.boundary.count = 0 := by
    by_contra h
    let i : Fin D.boundary.count := ⟨0, Nat.pos_of_ne_zero h⟩
    let T := D.reconstructionAtlas.torusInPrime D.reconstruction i
    exact HyperbolicQuotient.compact_hyperbolic_has_no_injective_torus G hyp T (inj i (1,1))
  exact ⟨empty, one_region_of_no_cuts D empty, whole_prime_of_no_cuts D empty⟩

end RicciFlowStacksProject.GeometricPieces

end


/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/

/-! # Fill the commuting square

Every based homomorphism from the fundamental group of the torus into the fundamental
group of a space is induced by a genuine continuous, based torus map. We choose two
coordinate loops, fill their commutator, and descend the full square to its torus quotient.
-/
set_option autoImplicit false
noncomputable section
open DifferentialGeometry.Topology Set Function
open scoped ContinuousMap
namespace RicciFlow.Geometrization.TorusMapRealization

abbrev Torus := (_root_.Circle × _root_.Circle)
private abbrev Source := loopCircle × loopCircle
private abbrev base : Source := (0,0)
private abbrev loopClass {X : Type*} [TopologicalSpace X] {x : X} (p : Path x x) :
    FundamentalGroup X x := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)
private def xLoop : Path base base := circleGeneratorPath.prod (Path.refl 0)
private def yLoop : Path base base := (Path.refl 0).prod circleGeneratorPath
private abbrev groupProd := fundamentalGroupProdEquiv (0 : loopCircle) (0 : loopCircle)

private theorem xCoordinates : groupProd (loopClass xLoop) = (loopClass circleGeneratorPath,1) := by
  apply groupProd.symm.injective
  rw [MulEquiv.symm_apply_apply, fundamentalGroupProdEquiv_symm_apply]
  rfl

private theorem yCoordinates : groupProd (loopClass yLoop) = (1,loopClass circleGeneratorPath) := by
  apply groupProd.symm.injective
  rw [MulEquiv.symm_apply_apply, fundamentalGroupProdEquiv_symm_apply]
  rfl

private theorem normal_form (a : FundamentalGroup Source base) :
    ∃ m n : ℤ, a = loopClass xLoop ^ m * loopClass yLoop ^ n := by
  obtain ⟨m,hm⟩ := exists_zpow_fundamentalGroup_loopCircle (groupProd a).1
  obtain ⟨n,hn⟩ := exists_zpow_fundamentalGroup_loopCircle (groupProd a).2
  refine ⟨m,n,groupProd.injective ?_⟩
  rw [map_mul,map_zpow,map_zpow,xCoordinates,yCoordinates]
  apply Prod.ext
  · change (groupProd a).1 = loopClass circleGeneratorPath ^ m * (1 : FundamentalGroup loopCircle 0) ^ n
    simpa only [one_zpow,mul_one] using hm
  · change (groupProd a).2 = (1 : FundamentalGroup loopCircle 0) ^ m * loopClass circleGeneratorPath ^ n
    simpa only [one_zpow,one_mul] using hn

private def wrap : C(unitInterval × unitInterval,Source) :=
  ⟨fun p => ((p.1.val : loopCircle),(p.2.val : loopCircle)),
    (circleGeneratorPath.continuous.comp continuous_fst).prodMk (circleGeneratorPath.continuous.comp continuous_snd)⟩

/-- Identifying both pairs of opposite edges of a square gives the parameter torus. -/
private theorem descend_square {X : Type*} [TopologicalSpace X] (F : C(unitInterval × unitInterval,X))
    (first : ∀ s, F (0,s) = F (1,s)) (second : ∀ t, F (t,0) = F (t,1)) :
    ∃ f : C(Source,X), ∀ u v : unitInterval, f ((u.val : loopCircle),(v.val : loopCircle)) = F (u,v) := by
  have quotient : _root_.Topology.IsQuotientMap wrap := _root_.Topology.IsQuotientMap.of_surjective_continuous
    (unitInterval_to_loopCircle_surjective.prodMap unitInterval_to_loopCircle_surjective) wrap.continuous
  have respect (γ : C(unitInterval,X)) (closed : γ 0 = γ 1) (s t : unitInterval)
      (same : (s.val : loopCircle) = (t.val : loopCircle)) : γ s = γ t := by
    let path : Path (γ 0) (γ 0) := ⟨γ,rfl,closed.symm⟩
    exact (pathToCircle_coe path s).symm.trans ((congrArg (pathToCircle path) same).trans (pathToCircle_coe path t))
  have factors : FactorsThrough F wrap := by
    rintro ⟨u,v⟩ ⟨w,z⟩ equal
    have e₁ := congrArg Prod.fst equal
    have e₂ := congrArg Prod.snd equal
    have a := respect (F.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ v))) (first v) u w e₁
    have b := respect (F.comp ((ContinuousMap.const _ w).prodMk (ContinuousMap.id _))) (second w) v z e₂
    exact a.trans b
  exact ⟨quotient.lift F factors,fun u v => DFunLike.congr_fun (quotient.lift_comp F factors) (u,v)⟩

private theorem realizes_periodic_torus {X : Type*} [TopologicalSpace X] (x : X)
    (φ : FundamentalGroup Source base →* FundamentalGroup X x) :
    ∃ (f : C(Source,X)) (based : f base = x), FundamentalGroup.mapOfEq f based = φ := by
  let a : Path x x := (φ (loopClass xLoop)).toPath.out
  let b : Path x x := (φ (loopClass yLoop)).toPath.out
  have ha : loopClass a = φ (loopClass xLoop) := Quotient.out_eq _
  have hb : loopClass b = φ (loopClass yLoop) := Quotient.out_eq _
  have xy : loopClass xLoop * loopClass yLoop = loopClass yLoop * loopClass xLoop := by
    apply groupProd.injective
    simp only [map_mul,xCoordinates,yCoordinates,Prod.mk_mul_mk,one_mul,mul_one]
  have commute : (b.trans a).Homotopic (a.trans b) := by
    apply Path.Homotopic.Quotient.exact
    change loopClass a * loopClass b = loopClass b * loopClass a
    rw [ha,hb,← map_mul,← map_mul,xy]
  obtain ⟨F,bottom,top,left,right⟩ := exists_square_of_boundary_homotopic b b a a commute
  obtain ⟨f,values⟩ := descend_square F (fun s => (bottom s).trans (top s).symm)
    (fun t => (left t).trans (right t).symm)
  have atX (s : unitInterval) : f (xLoop s) = a s := (values s 0).trans (left s)
  have atY (s : unitInterval) : f (yLoop s) = b s := (values 0 s).trans (bottom s)
  have based : f base = x := by simpa only [Path.source] using atX 0
  have image (γ : Path base base) (η : Path x x) (agreement : ∀ t, f (γ t) = η t) :
      FundamentalGroup.mapOfEq f based (loopClass γ) = loopClass η := by
    rw [FundamentalGroup.mapOfEq_apply]
    change Path.Homotopic.Quotient.mk ((γ.map f.continuous).cast based.symm based.symm) = Path.Homotopic.Quotient.mk η
    apply congrArg Path.Homotopic.Quotient.mk
    exact Path.ext (funext agreement)
  refine ⟨f,based,MonoidHom.ext fun z => ?_⟩
  obtain ⟨m,n,rfl⟩ := normal_form z
  simp only [map_mul,map_zpow,(image _ _ atX).trans ha,(image _ _ atY).trans hb]

private def torusChart (p : Torus) : Source ≃ₜ Torus :=
  ((AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).prodCongr
    (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0))).trans (Homeomorph.mulLeft p)

private theorem torusChart_base (p : Torus) : torusChart p base = p := by
  change p * ((AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)) 0,
    (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)) 0) = p
  simp only [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_zero]
  exact mul_one p

/-- On the actual product of unit circles and at any prescribed marked point, every
homomorphism is the induced homomorphism of a continuous based map into X. -/
theorem realize_torus_homomorphism {X : Type*} [TopologicalSpace X] (p : Torus) (x : X)
    (φ : FundamentalGroup Torus p →* FundamentalGroup X x) :
    ∃ (f : C(Torus,X)) (based : f p = x), FundamentalGroup.mapOfEq f based = φ := by
  let chart := torusChart p
  let a : C(Source,Torus) := ⟨chart,chart.continuous⟩
  let b : C(Torus,Source) := ⟨chart.symm,chart.symm.continuous⟩
  have a0 : a base = p := torusChart_base p
  have b0 : b p = base := chart.injective ((chart.apply_symm_apply p).trans a0.symm)
  let A := FundamentalGroup.mapOfEq a a0
  let B := FundamentalGroup.mapOfEq b b0
  have inverse : A.comp B = MonoidHom.id _ := by
    ext1 z
    induction z using Path.Homotopic.Quotient.ind with
    | mk γ =>
      change FundamentalGroup.mapOfEq a a0 (FundamentalGroup.mapOfEq b b0 (loopClass γ)) = loopClass γ
      rw [FundamentalGroup.mapOfEq_apply,FundamentalGroup.mapOfEq_apply]
      change Path.Homotopic.Quotient.mk
        ((((γ.map b.continuous).cast b0.symm b0.symm).map a.continuous).cast a0.symm a0.symm) =
        Path.Homotopic.Quotient.mk γ
      apply congrArg Path.Homotopic.Quotient.mk
      exact Path.ext (funext fun t => chart.apply_symm_apply (γ t))
  obtain ⟨t,ht,realizes⟩ := realizes_periodic_torus x (φ.comp A)
  refine ⟨t.comp b,(congrArg t b0).trans ht,?_⟩
  rw [fundamentalGroup_mapOfEq_comp b t b0 ht,realizes]
  change (φ.comp A).comp B = φ
  rw [MonoidHom.comp_assoc,inverse,MonoidHom.comp_id]

/-- If the original torus subgroup was injected, so is the induced map on fundamental
groups of the constructed continuous torus. The prescribed mark lands at x. -/
theorem realize_injective_torus_map {X : Type*} [TopologicalSpace X] (p : Torus) (x : X)
    (φ : FundamentalGroup Torus p →* FundamentalGroup X x) (inj : Injective φ) :
    ∃ (f : C(Torus,X)) (based : f p = x), FundamentalGroup.mapOfEq f based = φ ∧
      Injective (FundamentalGroup.map f p) := by
  obtain ⟨f,based,equal⟩ := realize_torus_homomorphism p x φ
  refine ⟨f,based,equal,?_⟩
  intro u v same
  apply inj
  rw [← equal]
  simp only [FundamentalGroup.mapOfEq_apply]
  exact congrArg (fun a : FundamentalGroup X (f p) => a.toPath.cast based.symm based.symm) same

open scoped Matrix
private def timesTwo : Matrix (Fin 2) (Fin 2) ℤ := !![2, 0; 0, 1]
def doubleFirst : C(Torus,Torus) := Circle.matrixContinuousMap timesTwo

theorem doubleFirst_apply (p : Torus) : doubleFirst p = (p.1 ^ (2 : ℕ),p.2) := by
  simp [doubleFirst,Circle.matrixContinuousMap,Circle.matrixMap,timesTwo]

private theorem doubleFirst_base : doubleFirst (1,1) = (1,1) :=
  Circle.matrixContinuousMap_one timesTwo

/-- This map doubles horizontal winding and preserves vertical winding. -/
theorem doubleFirst_winding (a : FundamentalGroup Torus (1,1)) :
    GC.Topology.torusFundamentalGroup (FundamentalGroup.mapOfEq doubleFirst doubleFirst_base a) =
      (Multiplicative.ofAdd (2 * (GC.Topology.torusFundamentalGroup a).1.toAdd),
        (GC.Topology.torusFundamentalGroup a).2) := by
  change GC.Topology.torusFundamentalGroup (FundamentalGroup.mapOfEq (Circle.matrixContinuousMap timesTwo)
    (Circle.matrixContinuousMap_one timesTwo) a) = _
  rw [GC.Topology.torusFundamentalGroup_map_matrix]
  simp [timesTwo,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

/-- Distinguish injectivity on π₁ from injectivity of the underlying map: (z,w) ↦ (z²,w). -/
theorem doubleFirst_piOne_and_points :
    Injective (FundamentalGroup.map doubleFirst (1,1)) ∧ ¬ Injective doubleFirst := by
  constructor
  · intro a b agree
    have basedEqual : FundamentalGroup.mapOfEq doubleFirst doubleFirst_base a =
        FundamentalGroup.mapOfEq doubleFirst doubleFirst_base b := by
      simp only [FundamentalGroup.mapOfEq_apply]
      exact congrArg (fun u : FundamentalGroup Torus (doubleFirst (1,1)) =>
        u.toPath.cast doubleFirst_base.symm doubleFirst_base.symm) agree
    have coordinates := congrArg GC.Topology.torusFundamentalGroup basedEqual
    rw [doubleFirst_winding,doubleFirst_winding] at coordinates
    have first := congrArg (fun z : Multiplicative ℤ × Multiplicative ℤ => z.1.toAdd) coordinates
    have second := congrArg (fun z : Multiplicative ℤ × Multiplicative ℤ => z.2) coordinates
    have cancel : (GC.Topology.torusFundamentalGroup a).1.toAdd =
        (GC.Topology.torusFundamentalGroup b).1.toAdd := by
      change (2 : ℤ) * (GC.Topology.torusFundamentalGroup a).1.toAdd =
        (2 : ℤ) * (GC.Topology.torusFundamentalGroup b).1.toAdd at first
      omega
    exact GC.Topology.torusFundamentalGroup.injective (Prod.ext (Multiplicative.toAdd.injective cancel) second)
  · intro injective
    have equal : doubleFirst (-1,1) = doubleFirst (1,1) := by simp [doubleFirst_apply]
    have first : (-1 : _root_.Circle) = 1 := congrArg Prod.fst (injective equal)
    have impossible := congrArg (fun z : _root_.Circle => (z : ℂ)) first
    norm_num at impossible


end RicciFlow.Geometrization.TorusMapRealization

section MarkedClosedRegion
noncomputable section
open Set Function DifferentialGeometry DifferentialGeometry.Topology
open GC.Endpoint GC.Topology GC.GraphManifold
open RicciFlowStacksProject.GeometricPieces
open scoped Manifold ContDiff ContinuousMap
namespace RicciFlow.Geometrization.MarkedHyperbolicBoundary
universe u

/-- A torus subgroup marked algebraically suffices to exclude a compact complete
hyperbolic geometric structure, since its homomorphism is represented by an actual torus map. -/
theorem marked_group_excludes_closed_hyperbolic
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N] [CompactSpace N]
    (x : N) (φ : FundamentalGroup GC.Endpoint.Torus (1,1) →* FundamentalGroup N x) (inj : Injective φ)
    (g : GC.Geometry.GeometricStructure (𝓡 3) N) : g.model ≠ .hyperbolic := by
  obtain ⟨f,_,_,hf⟩ := TorusMapRealization.realize_injective_torus_map (1,1) x φ inj
  exact fun hyp => HyperbolicQuotient.compact_hyperbolic_has_no_injective_torus g hyp f hf

/-- If an observed component carries a marked torus subgroup and has no cuts, none of its
regions can carry a hyperbolic-interior certificate. The metric is the one transported from
that region, and compactness comes from its equality with the whole connected component. -/
theorem no_cuts_rules_out_hyperbolic_interior
    (P : ConnectedClosedOrientedManifold.{u} 3) (x : P.Carrier)
    (φ : FundamentalGroup GC.Endpoint.Torus (1,1) →* FundamentalGroup P.Carrier x) (inj : Injective φ)
    (D : TorusDecomposition P) (none : D.boundary.count = 0) (i : Fin D.components.count)
    (geo : D.carrier.InteriorGeometry (D.components.piece i)) : ¬ isHyperbolicInteriorGeometry geo := by
  let R := region D i
  have full : (R : Set P.Carrier) = univ := whole_prime_of_no_cuts D none i
  have mem (p : P.Carrier) : p ∈ R := by change p ∈ (R : Set P.Carrier); rw [full]; exact mem_univ _
  let inside : C(P.Carrier,R) := ⟨fun p => ⟨p,mem p⟩,continuous_id.subtype_mk _⟩
  let back : C(R,P.Carrier) := ⟨Subtype.val,continuous_subtype_val⟩
  have enter := injective_fundamentalGroup_map_of_leftInverse inside back (fun _ => rfl) x
  let : CompactSpace R := isCompact_iff_compactSpace.mp (show IsCompact (R : Set P.Carrier) by rw [full]; exact isCompact_univ)
  let : ConnectedSpace R := isConnected_iff_connectedSpace.mp (show IsConnected (R : Set P.Carrier) by rw [full]; exact isConnected_univ)
  let metric := geometryInPrime D i geo
  exact fun hyp => marked_group_excludes_closed_hyperbolic (inside x) ((FundamentalGroup.map inside x).comp φ)
    (enter.comp inj) metric hyp

#print axioms marked_group_excludes_closed_hyperbolic
#print axioms no_cuts_rules_out_hyperbolic_interior
end RicciFlow.Geometrization.MarkedHyperbolicBoundary
end
end MarkedClosedRegion
