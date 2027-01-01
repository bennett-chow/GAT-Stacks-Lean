import IndexTheory.Geometry.CompactProductCollarAssembly
import IndexTheory.Geometry.ALECanonicalTruncationClass

/-!
# Transport of the boundary signature

* `boundarySignature_eq_of_homeomorph`: the boundary signature of a compact oriented four-manifold
  with boundary depends only on `(K, ∂K, [K, ∂K])` up to homeomorphism.
* `boundarySignature_eq_of_partialDiffeomorph`: an orientation-preserving partial diffeomorphism
  `j : M ⇢ N` carrying a compact smooth domain `K ⊆ j.source` onto `K'` preserves the boundary
  signature (atlas orientations induced from `o` and `o_N`).
-/

noncomputable section

open Set Manifold CategoryTheory DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.SingularPair
open scoped Manifold ContDiff Topology

namespace IndexTheory

namespace NeckDouble

open IndexTheory.DeRham IndexTheory.Topology

local notation "E4" => EuclideanSpace ℝ (Fin 4)

section Homeomorph

variable {X X' : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] [T2Space X] [CompactSpace X]
  [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 4) X']
  [IsManifold (𝓡∂ 4) ∞ X'] [T2Space X'] [CompactSpace X']

/-- **Topological invariance of the boundary signature**: it depends only on the pair `(X, ∂X)` and
the relative fundamental class, up to homeomorphism. -/
theorem boundarySignature_eq_of_homeomorph (o : ManifoldOrientation (𝓡∂ 4) X 4)
    (o' : ManifoldOrientation (𝓡∂ 4) X' 4) (h : X ≃ₜ X')
    (hb : h '' (𝓡∂ 4).boundary X = (𝓡∂ 4).boundary X')
    (hc : SSetPair.homologyMap
        (pairIsoOfHomeomorph (X := TopCat.of X) (Y := TopCat.of X') h hb).hom
        (ModuleCat.of ℝ (ULift.{0} ℝ)) (3 + 1) (realRelativeFundamentalClass (n := 3) o) =
      realRelativeFundamentalClass (n := 3) o') :
    boundarySignature o = boundarySignature o' := by
  have h1 := sigPos_ssetImageCupPairing_homeomorph (X := TopCat.of X) (Y := TopCat.of X') h hb 2
    (realRelativeFundamentalClass (n := 3) o)
  have h2 := sigNeg_ssetImageCupPairing_homeomorph (X := TopCat.of X) (Y := TopCat.of X') h hb 2
    (realRelativeFundamentalClass (n := 3) o)
  unfold boundarySignature
  rw [← hc]
  exact (congrArg₂ (fun a b : ℕ => (a : ℤ) - b) h1 h2).symm

end Homeomorph

section BallPush

variable {M N : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  [TopologicalSpace N] [ChartedSpace E4 N] [IsManifold (𝓡 4) ∞ N]

open Classical in
/-- **Pushing an oriented ball forward** along an orientation-preserving partial diffeomorphism
(read off a set `s ⊆ j.source` containing the ball, constant outside `s`). -/
def pushBall (j : PartialDiffeomorph (𝓡 4) (𝓡 4) M N ∞) {o : ManifoldOrientation (𝓡 4) M 4}
    {oN : ManifoldOrientation (𝓡 4) N 4}
    (hor : ∀ x (hx : x ∈ j.source), Orientation.map (Fin 4)
      ((j.isLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ hx).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv (o.orientation x) = oN.orientation (j x))
    (ψ : OrientedBallParam 3 o) {s : Set M} (hs : s ⊆ j.source)
    (himg : ψ.toFun '' ψ.domain ⊆ s) : OrientedBallParam 3 oN where
  domain := ψ.domain
  isOpen_domain := ψ.isOpen_domain
  closedBall_subset := ψ.closedBall_subset
  tauMap_mem := ψ.tauMap_mem
  toFun y := if ψ.toFun y ∈ s then j (ψ.toFun y) else j (ψ.toFun 0)
  contMDiffOn := by
    refine (j.contMDiffOn_toFun.comp ψ.contMDiffOn
      (fun y hy => hs (himg ⟨y, hy, rfl⟩))).congr fun y hy => ?_
    simp only [himg ⟨y, hy, rfl⟩, ↓reduceIte, Function.comp_apply]
  injOn := by
    intro a ha b hb hab
    simp only [himg ⟨a, ha, rfl⟩, himg ⟨b, hb, rfl⟩, ↓reduceIte] at hab
    exact ψ.injOn ha hb (j.toPartialEquiv.injOn (hs (himg ⟨a, ha, rfl⟩))
      (hs (himg ⟨b, hb, rfl⟩)) hab)
  isOpen_image V hV hVo := by
    have himV : (fun y => if ψ.toFun y ∈ s then j (ψ.toFun y) else j (ψ.toFun 0)) '' V =
        (j : M → N) '' (ψ.toFun '' V) := by
      rw [image_image]
      refine image_congr fun y hy => ?_
      simp only [himg ⟨y, hV hy, rfl⟩, ↓reduceIte]
    rw [himV]
    exact image_opens_isOpen j (U := ⟨ψ.toFun '' V, ψ.isOpen_image V hV hVo⟩)
      (by rintro _ ⟨y, hy, rfl⟩; exact hs (himg ⟨y, hV hy, rfl⟩))
  orientation_eq y hy := by
    obtain ⟨e, he, ho⟩ := ψ.orientation_eq y hy
    have hxs : ψ.toFun y ∈ s := himg ⟨y, hy, rfl⟩
    have hx : ψ.toFun y ∈ j.source := hs hxs
    let A := (j.isLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ hx).mfderivToContinuousLinearEquiv
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hxy : j (ψ.toFun y) =
        (if ψ.toFun y ∈ s then j (ψ.toFun y) else j (ψ.toFun 0)) := by
      simp only [hxs, ↓reduceIte]
    refine ⟨e.trans A, fun v => ?_, orientation_map_eq_of_eq oN hxy (e.trans A) ?_⟩
    · have heq : (fun y => if ψ.toFun y ∈ s then j (ψ.toFun y) else j (ψ.toFun 0)) =ᶠ[𝓝 y]
          (j : M → N) ∘ ψ.toFun := by
        filter_upwards [ψ.isOpen_domain.mem_nhds hy] with z hz
        simp only [himg ⟨z, hz, rfl⟩, ↓reduceIte, Function.comp_apply]
      have hψd : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) (𝓡 4) ψ.toFun y :=
        (ψ.contMDiffOn.contMDiffAt (ψ.isOpen_domain.mem_nhds hy)).mdifferentiableAt (by simp)
      rw [heq.mfderiv_eq]
      erw [mfderiv_comp_apply (f := ψ.toFun) (g := (j : M → N)) y
        (j.mdifferentiableAt (by simp) hx) hψd]
      change mfderiv (𝓡 4) (𝓡 4) j (ψ.toFun y) (e v) = _
      rw [he v]
    · erw [← DifferentialGeometry.VectorBundle.map_orientation_trans_between, ho]
      exact hor _ hx

open Classical in
theorem pushBall_toFun_of_mem (j : PartialDiffeomorph (𝓡 4) (𝓡 4) M N ∞)
    {o : ManifoldOrientation (𝓡 4) M 4} {oN : ManifoldOrientation (𝓡 4) N 4}
    (hor : ∀ x (hx : x ∈ j.source), Orientation.map (Fin 4)
      ((j.isLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ hx).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv (o.orientation x) = oN.orientation (j x))
    (ψ : OrientedBallParam 3 o) {s : Set M} (hs : s ⊆ j.source)
    (himg : ψ.toFun '' ψ.domain ⊆ s) {y : Fin 4 → ℝ} (hy : ψ.toFun y ∈ s) :
    (pushBall j hor ψ hs himg).toFun y = j (ψ.toFun y) := by
  change (if ψ.toFun y ∈ s then j (ψ.toFun y) else j (ψ.toFun 0)) = _
  simp only [hy, ↓reduceIte]

open Classical in
theorem pushBall_toFun_of_not_mem (j : PartialDiffeomorph (𝓡 4) (𝓡 4) M N ∞)
    {o : ManifoldOrientation (𝓡 4) M 4} {oN : ManifoldOrientation (𝓡 4) N 4}
    (hor : ∀ x (hx : x ∈ j.source), Orientation.map (Fin 4)
      ((j.isLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ hx).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv (o.orientation x) = oN.orientation (j x))
    (ψ : OrientedBallParam 3 o) {s : Set M} (hs : s ⊆ j.source)
    (himg : ψ.toFun '' ψ.domain ⊆ s) {y : Fin 4 → ℝ} (hy : ψ.toFun y ∉ s) :
    (pushBall j hor ψ hs himg).toFun y = j (ψ.toFun 0) := by
  change (if ψ.toFun y ∈ s then j (ψ.toFun y) else j (ψ.toFun 0)) = _
  simp only [hy, ↓reduceIte]

end BallPush

section Restrict

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]

/-- An open partial homeomorphism carries the interior of `K ⊆ source` onto the interior of the
image. -/
theorem image_interior_eq (e : OpenPartialHomeomorph M N) {K : Set M} (hKs : K ⊆ e.source) :
    e '' interior K = interior (e '' K) := by
  apply Subset.antisymm
  · exact interior_maximal (image_mono interior_subset)
      (e.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hKs))
  · intro y hy
    have hWt : interior (e '' K) ⊆ e.target := fun y' hy' => by
      obtain ⟨x, hx, rfl⟩ := interior_subset hy'
      exact e.map_source (hKs hx)
    have hopen : IsOpen (e.symm '' interior (e '' K)) :=
      e.symm.isOpen_image_of_subset_source isOpen_interior hWt
    have hsub : e.symm '' interior (e '' K) ⊆ K := by
      rintro _ ⟨y', hy', rfl⟩
      obtain ⟨x, hx, rfl⟩ := interior_subset hy'
      rw [e.left_inv (hKs hx)]
      exact hx
    exact ⟨e.symm y, interior_maximal hsub hopen ⟨y, hy, rfl⟩, e.right_inv (hWt hy)⟩

/-- An open partial homeomorphism carries the frontier of a compact `K ⊆ source` onto the frontier
of the image. -/
theorem image_frontier_eq [T2Space M] [T2Space N] (e : OpenPartialHomeomorph M N) {K : Set M}
    (hK : IsCompact K) (hKs : K ⊆ e.source) : e '' frontier K = frontier (e '' K) := by
  have hK' : IsCompact (e '' K) := hK.image_of_continuousOn (e.continuousOn.mono hKs)
  rw [hK.isClosed.frontier_eq, hK'.isClosed.frontier_eq, ← image_interior_eq e hKs]
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hxi⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro ⟨z, hz, hzx⟩
    exact hxi ((e.injOn (hKs (interior_subset hz)) (hKs hx) hzx) ▸ hz)
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, fun hxi => hy ⟨x, hxi, rfl⟩⟩, rfl⟩

/-- **The restriction `K ≃ₜ e(K)`** of an open partial homeomorphism to a subset of its source. -/
def restrictHomeo (e : OpenPartialHomeomorph M N) {K : Set M} {K' : Set N} (hKs : K ⊆ e.source)
    (himg : e '' K = K') : K ≃ₜ K' where
  toFun x := ⟨e x, himg ▸ mem_image_of_mem e x.2⟩
  invFun y := ⟨e.symm y, by
    obtain ⟨x, hx, hxy⟩ := (himg ▸ y.2 : (y : N) ∈ e '' K)
    rw [← hxy, e.left_inv (hKs hx)]
    exact hx⟩
  left_inv x := Subtype.ext (e.left_inv (hKs x.2))
  right_inv y := Subtype.ext (by
    obtain ⟨x, hx, hxy⟩ := (himg ▸ y.2 : (y : N) ∈ e '' K)
    change e (e.symm y) = y
    rw [← hxy]
    exact e.right_inv (e.map_source (hKs hx)))
  continuous_toFun := ((e.continuousOn.mono hKs).comp_continuous continuous_subtype_val
    fun x => x.2).subtype_mk _
  continuous_invFun := by
    have hK't : K' ⊆ e.target := by
      rw [← himg]
      rintro _ ⟨x, hx, rfl⟩
      exact e.map_source (hKs hx)
    exact ((e.continuousOn_symm.mono hK't).comp_continuous continuous_subtype_val
      fun y => y.2).subtype_mk _

@[simp]
theorem restrictHomeo_apply_val (e : OpenPartialHomeomorph M N) {K : Set M} {K' : Set N}
    (hKs : K ⊆ e.source) (himg : e '' K = K') (x : K) :
    (restrictHomeo e hKs himg x : N) = e x := rfl

@[simp]
theorem restrictHomeo_symm_apply_val (e : OpenPartialHomeomorph M N) {K : Set M} {K' : Set N}
    (hKs : K ⊆ e.source) (himg : e '' K = K') (y : K') :
    ((restrictHomeo e hKs himg).symm y : M) = e.symm y := rfl

end Restrict

section Transport

variable {M N : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace E4 N] [IsManifold (𝓡 4) ∞ N] [T2Space N]

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 4) ∞ N] in
/-- The restriction of `j` maps the atlas boundary of `K` onto that of `K' = j(K)`. -/
theorem restrictHomeo_image_boundary (j : PartialDiffeomorph (𝓡 4) (𝓡 4) M N ∞) {K : Set M}
    {K' : Set N} (C : SmoothBoundaryAtlas (𝓡 4) 4 K) (C' : SmoothBoundaryAtlas (𝓡 4) 4 K')
    (hK : IsCompact K) (hKs : K ⊆ j.source) (himg : j '' K = K') :
    let _ := C.toChartedSpace
    let _ := C'.toChartedSpace
    restrictHomeo j.toOpenPartialHomeomorph hKs himg '' (𝓡∂ 4).boundary K =
      (𝓡∂ 4).boundary K' := by
  intro _ _
  set e := j.toOpenPartialHomeomorph
  have hK' : IsCompact K' := himg ▸ hK.image_of_continuousOn (e.continuousOn.mono hKs)
  have hint : e '' interior K = interior K' := by
    rw [image_interior_eq e hKs]
    exact congrArg interior himg
  have hbK : ∀ x : K, x ∈ (𝓡∂ 4).boundary K ↔ x.val ∉ interior K := fun x => by
    have hb : x ∈ (𝓡∂ 4).boundary K ↔ x.val ∈ frontier K := mem_boundary_atlas_iff C x
    rw [hb, hK.isClosed.frontier_eq]
    exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩
  have hbK' : ∀ y : K', y ∈ (𝓡∂ 4).boundary K' ↔ y.val ∉ interior K' := fun y => by
    have hb : y ∈ (𝓡∂ 4).boundary K' ↔ y.val ∈ frontier K' := mem_boundary_atlas_iff C' y
    rw [hb, hK'.isClosed.frontier_eq]
    exact ⟨fun h => h.2, fun h => ⟨y.2, h⟩⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [hbK']
    rw [hbK] at hx
    rintro hy
    rw [← hint] at hy
    obtain ⟨z, hz, hzx⟩ := hy
    apply hx
    have : z = x.val := e.injOn (hKs (interior_subset hz)) (hKs x.2) hzx
    exact this ▸ hz
  · intro hy
    refine ⟨(restrictHomeo e hKs himg).symm y, ?_, (restrictHomeo e hKs himg).apply_symm_apply y⟩
    rw [hbK]
    rw [hbK'] at hy
    intro hx
    apply hy
    rw [← hint]
    refine ⟨_, hx, ?_⟩
    have := congrArg Subtype.val ((restrictHomeo e hKs himg).apply_symm_apply y)
    exact this

/-- **Transport of the relative fundamental class** along an orientation-preserving partial
diffeomorphism carrying the compact smooth domain `K ⊆ j.source` onto `K'`. -/
theorem realRelativeFundamentalClass_restrictHomeo (j : PartialDiffeomorph (𝓡 4) (𝓡 4) M N ∞)
    {o : ManifoldOrientation (𝓡 4) M 4} {oN : ManifoldOrientation (𝓡 4) N 4}
    (hor : ∀ x (hx : x ∈ j.source), Orientation.map (Fin 4)
      ((j.isLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ hx).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv (o.orientation x) = oN.orientation (j x))
    {K : Set M} {K' : Set N} (C : SmoothBoundaryAtlas (𝓡 4) 4 K)
    (C' : SmoothBoundaryAtlas (𝓡 4) 4 K') (hK : IsCompact K) (hKs : K ⊆ j.source)
    (himg : j '' K = K') :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ := C'.toChartedSpace
    let _ := C'.isManifold
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let _ : CompactSpace K' := isCompact_iff_compactSpace.mp
      (himg ▸ hK.image_of_continuousOn (j.contMDiffOn_toFun.continuousOn.mono hKs))
    SSetPair.homologyMap
        (pairIsoOfHomeomorph (X := TopCat.of K) (Y := TopCat.of K')
          (restrictHomeo j.toOpenPartialHomeomorph hKs himg)
          (restrictHomeo_image_boundary j C C' hK hKs himg)).hom
        (ModuleCat.of ℝ (ULift.{0} ℝ)) (3 + 1) (realRelativeFundamentalClass (n := 3) (C.orientation o)) =
      realRelativeFundamentalClass (n := 3) (C'.orientation oN) := by
  intro _ _ _ _ _ _
  set e := j.toOpenPartialHomeomorph
  set h := restrictHomeo e hKs himg
  have hK' : IsCompact K' := himg ▸ hK.image_of_continuousOn (e.continuousOn.mono hKs)
  have hint : e '' interior K = interior K' := by
    rw [image_interior_eq e hKs]
    exact congrArg interior himg
  refine realRelativeFundamentalClass_map_eq (C.orientation o) (C'.orientation oN)
    (h : C(K, K')) _ h.injective ?_
  intro p hp
  have hpi : p.val ∈ interior K' := by
    by_contra hni
    have hb : p ∈ (𝓡∂ 4).boundary K' ↔ p.val ∈ frontier K' := mem_boundary_atlas_iff C' p
    exact hp (hb.mpr ⟨subset_closure p.2, hni⟩)
  rw [← hint] at hpi
  obtain ⟨q, hq, hqp⟩ := hpi
  obtain ⟨ψ0, hψ00, hψ0K⟩ := exists_orientedBallParam_subset o q (isOpen_interior.mem_nhds hq)
  have hψ0K' : ψ0.toFun '' ψ0.domain ⊆ K := hψ0K.trans interior_subset
  set ψ1 := pushBall j hor ψ0 hKs hψ0K'
  have hψ1K : ψ1.toFun '' ψ1.domain ⊆ K' := by
    rintro _ ⟨y, hy, rfl⟩
    have hy0 : ψ0.toFun y ∈ K := hψ0K' ⟨y, hy, rfl⟩
    rw [pushBall_toFun_of_mem j hor ψ0 hKs hψ0K' hy0, ← himg]
    exact mem_image_of_mem _ hy0
  have h00 : ψ0.toFun 0 ∈ K :=
    hψ0K' ⟨0, ψ0.closedBall_subset (Metric.mem_closedBall_self zero_le_one), rfl⟩
  have hψ1 : ∀ y, ψ1.toFun y ∈ K' := by
    intro y
    by_cases hy : ψ0.toFun y ∈ K
    · rw [pushBall_toFun_of_mem j hor ψ0 hKs hψ0K' hy, ← himg]
      exact mem_image_of_mem _ hy
    · rw [pushBall_toFun_of_not_mem j hor ψ0 hKs hψ0K' hy, ← himg]
      exact mem_image_of_mem _ h00
  refine ⟨ψ0.toAtlas C hψ0K', ψ1.toAtlas C' hψ1K, ?_, ?_⟩
  · apply Subtype.ext
    rw [OrientedBallParam.toAtlas_toFun_val C' ψ1 hψ1K 0 (hψ1 0),
      pushBall_toFun_of_mem j hor ψ0 hKs hψ0K' h00, hψ00]
    exact hqp
  · intro y
    apply Subtype.ext
    rw [OrientedBallParam.toAtlas_toFun_val C' ψ1 hψ1K y (hψ1 y)]
    by_cases hy : ψ0.toFun y ∈ K
    · change e ((ψ0.toAtlas C hψ0K').toFun y : M) = _
      rw [OrientedBallParam.toAtlas_toFun_val C ψ0 hψ0K' y hy,
        pushBall_toFun_of_mem j hor ψ0 hKs hψ0K' hy]
      rfl
    · change e ((ψ0.toAtlas C hψ0K').toFun y : M) = _
      rw [OrientedBallParam.toAtlas_toFun_val_of_not_mem C ψ0 hψ0K' y hy,
        pushBall_toFun_of_not_mem j hor ψ0 hKs hψ0K' hy]
      rfl

/-- **The boundary signature is invariant under orientation-preserving partial diffeomorphisms**
carrying one compact smooth domain onto another. -/
theorem boundarySignature_eq_of_partialDiffeomorph (j : PartialDiffeomorph (𝓡 4) (𝓡 4) M N ∞)
    {o : ManifoldOrientation (𝓡 4) M 4} {oN : ManifoldOrientation (𝓡 4) N 4}
    (hor : ∀ x (hx : x ∈ j.source), Orientation.map (Fin 4)
      ((j.isLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ hx).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv (o.orientation x) = oN.orientation (j x))
    {K : Set M} {K' : Set N} (C : SmoothBoundaryAtlas (𝓡 4) 4 K)
    (C' : SmoothBoundaryAtlas (𝓡 4) 4 K') (hK : IsCompact K) (hKs : K ⊆ j.source)
    (himg : j '' K = K') :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ := C'.toChartedSpace
    let _ := C'.isManifold
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let _ : CompactSpace K' := isCompact_iff_compactSpace.mp
      (himg ▸ hK.image_of_continuousOn (j.contMDiffOn_toFun.continuousOn.mono hKs))
    boundarySignature (C.orientation o) = boundarySignature (C'.orientation oN) := by
  intro _ _ _ _ _ _
  exact boundarySignature_eq_of_homeomorph _ _ _ _
    (realRelativeFundamentalClass_restrictHomeo j hor C C' hK hKs himg)

end Transport

end NeckDouble

end IndexTheory
