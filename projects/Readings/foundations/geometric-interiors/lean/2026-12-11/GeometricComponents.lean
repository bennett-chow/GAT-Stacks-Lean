import DifferentialGeometry.Topology.ThreeManifold.TorusCut.Coverage
import DifferentialGeometry.Topology.ThreeManifold.TorusCut.TorusCylinder
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.NoCuts
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusDecompositionPresentation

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
