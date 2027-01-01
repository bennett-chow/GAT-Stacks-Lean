import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Geometrization
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ClosedOrientedStage
import DifferentialGeometry.Geometry.Hyperbolic.HaarCovolume
import DifferentialGeometry.Geometry.Hyperbolic.ProjectionMetric
import DifferentialGeometry.Geometry.Hyperbolic.ProjectiveDeckGroup
import DifferentialGeometry.Geometry.Hyperbolic.ProjectiveQuotient
import DifferentialGeometry.Geometry.Hyperbolic.ThinRegionCharts
import DifferentialGeometry.Geometry.Thurston.ConstantCurvatureAtlas
import DifferentialGeometry.Geometry.Thurston.HyperbolicPieceCover
import DifferentialGeometry.Topology.LocalDegree.ChartParityGerm
import DifferentialGeometry.Topology.LocalDegree.EuclideanLinearization
import DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible
import DifferentialGeometry.Topology.PiecewiseLinear.Moise352Producer
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.NoCuts
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusDecompositionPresentation
import DifferentialGeometry.Topology.ThreeManifold.OrientationParity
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

/-! # Orient a smoothing using topologically positive coordinate charts

A transition is positive if its local Brouwer degree is +1. No derivatives
appear in the input, so replacing the smooth atlas leaves this choice intact.
-/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.LocalDegree DifferentialGeometry.Topology.Manifold
open Set Filter
open scoped Manifold ContDiff Topology

namespace RicciFlowStacksProject.ChartOrientation
universe u
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [TopologicalSpace M]

/-- An oriented topological atlas. Choose a chart at every point, with all
transition germs on all overlaps of positive local degree (parity zero). -/
structure PositiveAtlas (M : Type u) [TopologicalSpace M] where
  chart : M → OpenPartialHomeomorph M E
  center : ∀ x, x ∈ (chart x).source
  positive : ∀ p q x (hp : x ∈ (chart p).source) (hq : x ∈ (chart q).source),
    chartOrientationParity (d := 2) (chart p) (chart q) x hp hq = 0

/-- The orientation sign of any coordinate chart at a point of its domain. -/
def chartSign (A : PositiveAtlas M) (c : OpenPartialHomeomorph M E) (x : c.source) : ZMod 2 :=
  chartOrientationParity (d := 2) (A.chart x) c x (A.center _) x.2

private theorem chartSign_from (A : PositiveAtlas M) (c : OpenPartialHomeomorph M E)
    (p : M) (x : c.source) (hx : x.val ∈ (A.chart p).source) :
    chartSign A c x = chartOrientationParity (A.chart p) c x hx x.2 := by
  unfold chartSign
  rw [← chartOrientationParity_add (A.chart x) (A.chart p) c x (A.center _) hx x.2,
    A.positive, zero_add]

/-- In a fixed chart its sign stays constant near any chosen point. -/
theorem chartSign_locallyConstant [LocallyConnectedSpace M] (A : PositiveAtlas M)
    (c : OpenPartialHomeomorph M E) : IsLocallyConstant (chartSign A c) := by
  refine (IsLocallyConstant.iff_exists_open _).mpr ?_
  intro x
  let U := c.source ∩ (A.chart x).source
  have hxU : x.val ∈ U := ⟨x.2, A.center _⟩
  have hU : IsOpen U := c.open_source.inter (A.chart x).open_source
  let V := connectedComponentIn U x.val
  have hV : V ⊆ U := connectedComponentIn_subset _ _
  have hxV : x.val ∈ V := mem_connectedComponentIn hxU
  refine ⟨Subtype.val ⁻¹' V, (hU.connectedComponentIn).preimage continuous_subtype_val, hxV, ?_⟩
  intro y hy
  rw [chartSign_from A c x y (hV hy).2, chartSign_from A c x x hxU.2]
  exact chartOrientationParity_eq_of_isPreconnected _ _ isPreconnected_connectedComponentIn
    (fun _ hz => (hV hz).2) (fun _ hz => (hV hz).1) hy hxV

/- The next coordinate calculation uses the local-degree argument in the paper library’s
`Topology/ThreeManifold/OrientationParity.lean`. -/
private theorem embeddingOrientationParity_eq_of_differentiableAt {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    (hf : ContinuousOn f U) (hfi : InjOn f U) (x : U) (hd : DifferentiableAt ℝ f x)
    (hdet : LinearMap.det (fderiv ℝ f x).toLinearMap ≠ 0) :
    embeddingOrientationParity hU hf hfi x =
      if 0 < LinearMap.det (fderiv ℝ f x).toLinearMap then 0 else 1 := by
  have hfd : fderiv ℝ (fun w => f w - f x) x = fderiv ℝ f x := fderiv_sub_const _
  unfold embeddingOrientationParity
  rw [euclideanLocalDegree_eq_sign_det_fderiv _ (hd.sub_const _) (by rwa [hfd]), hfd]
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  · simp [sign_neg hneg, not_lt.mpr hneg.le]
  · simp [sign_pos hpos, hpos]

/-- Derivative criterion for chart parity, in dimension three. The local degree
of an invertible derivative is the sign of its determinant. -/
private theorem smooth_chart_parity [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
    (p : M) (x : (chartAt E p).source) :
    chartOrientationParity (d := 2) (chartAt E x.val) (chartAt E p) x.val
        (mem_chart_source E x.val) x.2 =
      if 0 < LinearMap.det ((preferredChartTangentEquiv (𝓡 3) p x.val x.2).toLinearEquiv : E →ₗ[ℝ] E)
      then 0 else 1 := by
  let c := chartAt E p
  let e := preferredChartTangentEquiv (𝓡 3) p x.val x.2
  have he : (e.toLinearEquiv : E →ₗ[ℝ] E) = (mfderiv (𝓡 3) (𝓡 3) c x.val).toLinearMap := by
    apply LinearMap.ext
    intro v
    change mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) p) x.val v = mfderiv (𝓡 3) (𝓡 3) c x.val v
    congr 2
  have hmd : MDifferentiableAt (𝓡 3) (𝓡 3) c x.val := by
    simpa [c, extChartAt] using (mdifferentiableAt_extChartAt (I := 𝓡 3) x.2)
  have hw : writtenInExtChartAt (𝓡 3) (𝓡 3) x.val c = c ∘ (chartAt E x.val).symm := by
    funext z
    simp [writtenInExtChartAt]
  have hd : DifferentiableAt ℝ (c ∘ (chartAt E x.val).symm) (chartAt E x.val x.val) := by
    have h := hmd.differentiableWithinAt_writtenInExtChartAt
    rw [hw] at h
    simpa [differentiableWithinAt_univ] using h
  have hfd : fderiv ℝ (c ∘ (chartAt E x.val).symm) (chartAt E x.val x.val) = mfderiv (𝓡 3) (𝓡 3) c x.val := by
    rw [hmd.mfderiv_abuse, hw]
    simp
  have hdet : LinearMap.det (fderiv ℝ (c ∘ (chartAt E x.val).symm) (chartAt E x.val x.val)).toLinearMap ≠ 0 := by
    rw [hfd, ← he]
    exact e.toLinearEquiv.isUnit_det'.ne_zero
  unfold chartOrientationParity
  exact (embeddingOrientationParity_eq_of_differentiableAt (d := 2) _ _ _ _ hd hdet).trans
    (congrArg (fun L : E →L[ℝ] E => if 0 < LinearMap.det L.toLinearMap then (0 : ZMod 2) else 1) hfd |>.trans
      (by rw [← he]))

private def signed (b : ZMod 2) : Orientation ℝ E (Fin 3) :=
  let positive := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation
  if b = 0 then positive else -positive

private def tangentSign [ChartedSpace E M] (A : PositiveAtlas M) (x : M) : ZMod 2 :=
  chartSign A (chartAt E x) ⟨x, mem_chart_source E x⟩

private theorem coordinate_orientation [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
    (A : PositiveAtlas M) (p : M) (x : (chartAt E p).source) :
    Orientation.map (Fin 3) (tangentChartEquiv (𝓡 3) M p x.val x.2) (signed (tangentSign A x.val)) =
      signed (chartSign A (chartAt E p) x) := by
  let e := (preferredChartTangentEquiv (𝓡 3) p x.val x.2).toLinearEquiv
  rw [tangentChartEquiv_eq_preferredChartTangentEquiv]
  have hc : tangentSign A x.val + (if 0 < LinearMap.det (e : E →ₗ[ℝ] E) then 0 else 1) =
      chartSign A (chartAt E p) x := by
    rw [← smooth_chart_parity p x]
    exact chartOrientationParity_add (A.chart x.val) (chartAt E x.val) (chartAt E p) x.val
      (A.center _) (mem_chart_source E x.val) x.2
  change Orientation.map (Fin 3) e (signed (tangentSign A x.val)) = signed (chartSign A (chartAt E p) x)
  rw [← hc]
  have card : Fintype.card (Fin 3) = Module.finrank ℝ E := by simp
  rcases lt_or_gt_of_ne e.isUnit_det'.ne_zero with hn | hp
  · simp only [ite_eq_right (not_lt.mpr hn.le)]
    have flips : ∀ b : ZMod 2, signed (b + 1) = - signed b := by
      intro b
      have two : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
      have wraps : (1 + 1 : ZMod 2) = 0 := by decide
      rcases two b with rfl | rfl <;> simp [signed, wraps]
      exact (neg_neg ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation : Orientation ℝ E (Fin 3))).symm
    exact ((Orientation.map_eq_neg_iff_det_neg _ e card).2 hn).trans (flips _).symm
  · simp only [ite_eq_left hp, add_zero]
    exact (Orientation.map_eq_iff_det_pos _ e card).2 hp

/-- In every smooth atlas on the given topological space, the prescribed
positive topological charts determine an orientation of its tangent spaces. -/
def tangentOrientation [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
    (A : PositiveAtlas M) : ManifoldOrientation (𝓡 3) M 3 where
  dimension_eq := by simp
  orientation x := signed (tangentSign A x)
  locally_constant p x hx := by
    let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
    let c := chartAt E p
    have hx' : x ∈ c.source := hx
    obtain ⟨U, hU, hxc, hconst⟩ := (chartSign_locallyConstant A c).exists_open ⟨x, hx'⟩
    have hsub : Subtype.val '' U ⊆ c.source := by
      rintro _ ⟨y, -, rfl⟩
      exact y.2
    refine ⟨Subtype.val '' U, c.open_source.isOpenMap_subtype_val U hU, ⟨⟨x,hx'⟩,hxc,rfl⟩, hsub, ?_⟩
    rintro y ⟨y',hy,rfl⟩
    exact (coordinate_orientation A p y').trans
      ((congrArg signed (hconst y' hy)).trans (coordinate_orientation A p ⟨x,hx'⟩).symm)

/-- The oriented topological charts also give all the ordinary charts needed
for three-dimensional smoothing on the original carrier. -/
@[instance_reducible] def PositiveAtlas.charts (A : PositiveAtlas M) : ChartedSpace E M where
  atlas := Set.range A.chart
  chartAt := A.chart
  mem_chart_source := A.center
  chart_mem_atlas p := ⟨p,rfl⟩

/-- A tangent orientation yields topologically positive charts on the same space.
The domains are restricted to neighborhoods where the chosen charts respect
the orientation at every point. -/
theorem positive_atlas_of_tangent [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
    (o : ManifoldOrientation (𝓡 3) M 3) : Nonempty (PositiveAtlas M) := by
  classical
  let O := DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.TangentOrientationSection.ofManifoldOrientation o
  choose c U hU center oriented using
    DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.exists_open_orientedChartSimplex O
  have inside (p y : M) (hy : y ∈ U p) : y ∈ (c p).source := by
    obtain ⟨T, hT⟩ := oriented p y hy
    exact hT ▸ T.center_mem
  let chart (p : M) := (c p).restrOpen (U p) (hU p)
  refine ⟨⟨chart, fun p => ⟨inside p p (center p), center p⟩, ?_⟩⟩
  intro p q x hp hq
  have hp' : x ∈ (c p).source ∩ U p := hp
  have hq' : x ∈ (c q).source ∩ U q := hq
  obtain ⟨S, hS⟩ := oriented p x hp'.2
  obtain ⟨T, hT⟩ := oriented q x hq'.2
  have h := DifferentialGeometry.Topology.OrientedChartSimplex.chartOrientationParity_eq_zero S T
  calc
    chartOrientationParity (chart p) (chart q) x hp hq =
        chartOrientationParity S.chart T.chart x S.center_mem T.center_mem :=
      chartOrientationParity_congr _ _ _ _ _ _ _ _ _
        (by rw [hS]; exact Filter.Eventually.of_forall (fun _ => rfl))
        (by rw [hT]; exact Filter.Eventually.of_forall (fun _ => rfl))
    _ = 0 := h

/-- Orientability is the same condition in any compatible smooth atlas. -/
theorem topological_iff_tangent [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M] :
    Nonempty (PositiveAtlas M) ↔ Nonempty (ManifoldOrientation (𝓡 3) M 3) := by
  constructor
  · rintro ⟨A⟩
    exact ⟨tangentOrientation A⟩
  · rintro ⟨o⟩
    exact positive_atlas_of_tangent o

end RicciFlowStacksProject.ChartOrientation
end

/-! # Geometrization from an oriented topological atlas -/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology GC.Endpoint
open RicciFlowStacksProject.ChartOrientation
open scoped Manifold ContDiff
namespace RicciFlowStacksProject.GeometricPieces
universe u
local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- Moise smoothing takes place on the given topological space. Its orientation
comes from the signs of the given topological chart transitions. For this smooth
structure the oriented connected sum recovers the original oriented carrier. -/
theorem geometrization_after_smoothing (M : Type u) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] (A : PositiveAtlas M) :
    ∃ C : ChartedSpace E M, ∃ S : @IsManifold ℝ _ E _ _ E _ (𝓡 3) ∞ M _ C,
      letI := C
      letI := S
      ∃ factors, isGeometricPrimeSum (ConnectedClosedOrientedManifold.mk
        ({Carrier := M, orientation := tangentOrientation A} : ClosedOrientedManifold 3)) factors := by
  let := A.charts
  obtain ⟨C, hC⟩ := PiecewiseLinear.exists_isManifold_three (M := M)
  refine ⟨C,hC,?_⟩
  let := C
  let := hC
  exact geometrization_on_open_components {Carrier := M, orientation := tangentOrientation A}

/-- For a closed connected topological three-manifold with positive topological
charts, the original space is homeomorphic to the connected sum of the smooth
geometric prime factors. The caller supplies no differentiable structure. -/
theorem topological_geometrization (M : Type u) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] (A : PositiveAtlas M) :
    ∃ factors : List (ConnectedClosedOrientedManifold.{u} 3), factors ≠ [] ∧
      (∀ P ∈ factors, IsPrime P) ∧ Nonempty ((finiteConnectedSum factors).Carrier ≃ₜ M) ∧
      ∀ P ∈ factors, ∃ D : GeometricDecomposition P, geometricRegions D := by
  obtain ⟨C, S, factors, nonempty, prime, ⟨reconstruction⟩, regions⟩ :=
    geometrization_after_smoothing M A
  exact ⟨factors, nonempty, prime, ⟨reconstruction.val.toHomeomorph⟩, regions⟩

end RicciFlowStacksProject.GeometricPieces
end

#print axioms RicciFlowStacksProject.GeometricPieces.topological_geometrization
#print axioms RicciFlowStacksProject.GeometricPieces.geometrization_after_smoothing
#print axioms RicciFlowStacksProject.ChartOrientation.topological_iff_tangent
#print axioms RicciFlowStacksProject.ChartOrientation.positive_atlas_of_tangent
#print axioms RicciFlowStacksProject.ChartOrientation.tangentOrientation
#print axioms RicciFlowStacksProject.ChartOrientation.chartSign_locallyConstant
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.exists_isManifold_three
#print axioms GC.Endpoint.geometrization_certificate
#print axioms RicciFlowStacksProject.GeometricPieces.geometrization_on_open_components
