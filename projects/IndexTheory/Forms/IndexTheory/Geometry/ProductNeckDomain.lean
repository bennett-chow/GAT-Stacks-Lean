import IndexTheory.Topology.BoundaryCylinderOrientation
import IndexTheory.Geometry.SmoothDomainLevelNormal
import IndexTheory.Geometry.CollarProductMetric
import DifferentialGeometry.Topology.Manifold.FiniteCollarBoundaryAtlas

/-!
# Compact domains bounded by a product neck (APS step G0)

Setting: a closed oriented Riemannian 4-manifold `(M, g)`, a 3-manifold `(Y, h)` and a
two-sided neck `c : Y × (-ε, ε) → M` (a partial diffeomorphism whose source contains
`Y × (-ε, ε)`). The domain `K ⊆ M` is a closed set which meets the neck exactly in the half
`t ≤ 0` and whose frontier lies in the neck.

Proved here, without further hypotheses on `K`:
* `frontier K = c(Y × {0})`;
* `K` carries a smooth boundary atlas (`SmoothBoundaryAtlas (𝓡 4) 4 K`, hence a
  `𝓡∂ 4` manifold-with-boundary structure) whose boundary points are exactly `c(Y × {0})`,
  and `K` is compact when `M` is;
* for every such atlas, `z ↦ c(z, 0)` is a diffeomorphism `Y ≃ ∂K` which, when `c` carries
  the time-first orientation of `Y × ℝ` to the orientation of `M` (so `∂_t`, the outward normal,
  comes first), carries the orientation of `Y` to the outward-first boundary orientation of `K`,
  and which, when `c` is an isometry from `h + dt²` (`Collar.productMetric h`) to `g` on the
  neck, is an isometry from `h` to the induced boundary metric;
* the product collar: `c` maps `Y × (-ε, 0]` into `K` and `Y × (0, ε)` into `M \ K`.
-/

noncomputable section
open Set Filter Manifold Module DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Boundary
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open scoped Manifold ContDiff Topology

open private exists_boundaryChart_of_cylinder_side from
  DifferentialGeometry.Topology.Manifold.FiniteCollarBoundaryAtlas

namespace IndexTheory

section ProductNeckDomain

variable {M Y : Type*}
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 4) ∞ M] in
/-- **The frontier of a product-neck domain is the middle slice of the neck.** -/
theorem frontier_productNeckDomain
    (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞) {ε : ℝ} (hε : 0 < ε)
    (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source) {K : Set M} (hK : IsClosed K)
    (hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0))
    (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε)) :
    frontier K = range (fun z : Y => c (z, 0)) := by
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  apply Subset.antisymm
  · intro x hx
    obtain ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := hfr hx
    rcases lt_trichotomy t 0 with htn | rfl | htp
    · exfalso
      let V := c '' (univ ×ˢ Ioo (-ε) 0)
      have hV : IsOpen V := c.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        (isOpen_univ.prod isOpen_Ioo)
        (fun w hw => hsrc ⟨mem_univ _, hw.2.1, lt_trans hw.2.2 hε⟩)
      have hVK : V ⊆ K := by
        rintro _ ⟨w, hw, rfl⟩
        exact (hside w.1 w.2 ⟨hw.2.1, lt_trans hw.2.2 hε⟩).mpr hw.2.2.le
      exact hx.2 (interior_maximal hVK hV ⟨(z, t), ⟨mem_univ _, ht.1, htn⟩, rfl⟩)
    · exact ⟨z, rfl⟩
    · exact absurd ((hside z t ht).mp (hK.frontier_subset hx)) (not_le.mpr htp)
  · rintro _ ⟨z, rfl⟩
    refine ⟨subset_closure ((hside z 0 h0).mpr le_rfl), fun hint => ?_⟩
    have hcont : ContinuousAt (fun t : ℝ => c (z, t)) 0 :=
      (c.toOpenPartialHomeomorph.continuousOn.continuousAt (c.open_source.mem_nhds (hsrc ⟨mem_univ _, h0⟩))).comp
        (continuousAt_const.prodMk continuousAt_id)
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), c (z, t) ∈ interior K :=
      hcont.preimage_mem_nhds (isOpen_interior.mem_nhds hint)
    have hev2 : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioo (-ε) ε := isOpen_Ioo.mem_nhds h0
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hev.and hev2)
    have hpos : (min (δ / 2) (ε / 2)) ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    obtain ⟨hin, hI⟩ := hball hpos
    have := (hside z _ hI).mp (interior_subset hin)
    exact absurd this (not_le.mpr (by positivity))

/-- **Smooth boundary atlas of a product-neck domain.** -/
theorem exists_smoothBoundaryAtlas_productNeckDomain
    (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞) {ε : ℝ} (hε : 0 < ε)
    (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source) {K : Set M} (hK : IsClosed K)
    (hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0))
    (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε)) :
    ∃ C : SmoothBoundaryAtlas (𝓡 4) 4 K,
      ∀ x : K, C.ambientChart x x.val 0 = 0 ↔ x.val ∈ range (fun z : Y => c (z, 0)) := by
  have hfront := frontier_productNeckDomain c hε hsrc hK hside hfr
  classical
  have hcharts : ∀ x : K,
      ∃ φ : PartialDiffeomorph (𝓡 4) (𝓡 4) M (EuclideanSpace ℝ (Fin 4)) ∞,
        x.val ∈ φ.source ∧ (∀ y ∈ φ.source, y ∈ K ↔ 0 ≤ φ y 0) ∧
        (φ x.val 0 = 0 ↔ x.val ∈ frontier K) := by
    intro x
    by_cases hx : x.val ∈ interior K
    · obtain ⟨φ, hxφ, hφK, hpos⟩ := exists_positiveChart_of_mem_open (n := 4) isOpen_interior hx
      refine ⟨φ, hxφ, fun y hy => iff_of_true (interior_subset (hφK hy)) (hpos y hy).le, ?_⟩
      exact iff_of_false (ne_of_gt (hpos x.val hxφ)) (fun hxf => hxf.2 hx)
    · have hxf : x.val ∈ frontier K := ⟨subset_closure x.property, hx⟩
      obtain ⟨z, hz⟩ := (hfront ▸ hxf)
      obtain ⟨φ, hxφ, hφ, hzφ⟩ := exists_boundaryChart_of_cylinder_side c hε hsrc false
        (by
          intro q t ht
          simpa only [Bool.false_eq_true, ↓reduceIte, neg_nonneg] using hside q t ht) z
      exact ⟨φ, hz ▸ hxφ, hφ, iff_of_true (hz ▸ hzφ) hxf⟩
  choose φ hmem hiff hz using hcharts
  refine ⟨⟨φ, hmem, hiff⟩, fun x => ?_⟩
  rw [← hfront]
  exact hz x

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 4) ∞ M] in
/-- **The product collar inside a product-neck domain:** `c` maps `Y × (-ε, 0]` into `K` and
`Y × (0, ε)` into the complement. -/
theorem productNeckDomain_collar
    (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞) {ε : ℝ} {K : Set M}
    (hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0)) :
    (∀ z t, t ∈ Ioc (-ε) 0 → c (z, t) ∈ K) ∧ (∀ z t, t ∈ Ioo 0 ε → c (z, t) ∉ K) := by
  refine ⟨fun z t ht => (hside z t ⟨ht.1, by linarith [ht.1, ht.2]⟩).mpr ht.2,
    fun z t ht hK => ?_⟩
  have := (hside z t ⟨by linarith [ht.1, ht.2], ht.2⟩).mp hK
  linarith [ht.1]

variable [T2Space M] [T2Space Y]

/-- **Boundary of a product-neck domain.** For every smooth boundary atlas `C` of `K`,
`z ↦ c(z, 0)` is a diffeomorphism `F : Y ≃ ∂K`. If `c` carries the time-first orientation of
`(Y, o_Y) × ℝ` to the orientation `o` of `M` along the middle slice, `F` carries `o_Y` to the
outward-first boundary orientation of `(K, C.orientation o)`. If `c` is an isometry from
`h + dt²` to `g` along the middle slice, `F` is an isometry from `h` to the induced boundary
metric of `g`. -/
theorem exists_boundaryDiffeomorph_productNeckDomain
    (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞) {ε : ℝ} (hε : 0 < ε)
    (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source) {K : Set M} (hK : IsClosed K)
    (hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0))
    (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
    (C : SmoothBoundaryAtlas (𝓡 4) 4 K)
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
    (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
    (hpos : ∀ z : Y, Orientation.map (Fin 4)
      ((c.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞
        (hsrc ⟨mem_univ z, by linarith, hε⟩)).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv
        ((timeFirstOrientation h oY).orientation (z, 0)) = o.orientation (c (z, 0)))
    (hiso : ∀ (z : Y) (v w : EuclideanSpace ℝ (Fin 3) × ℝ),
      g.inner (c (z, 0)) (mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) c (z, 0) v)
        (mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) c (z, 0) w) =
        (Collar.productMetric h).inner (z, 0) v w) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    ∃ F : Y ≃ₘ⟮𝓡 3, HasSmoothBoundary.boundaryModel (𝓡∂ 4)⟯ BoundaryManifold (𝓡∂ 4) K,
      (∀ z, (F z).val.val = c (z, 0)) ∧
      F.preservesOrientation oY (boundaryOrientation (C.inducedMetric g) (C.orientation o)) ∧
      ∀ z (v w : EuclideanSpace ℝ (Fin 3)),
        (inducedMetric (C.inducedMetric g)).inner (F z)
          (mfderiv (𝓡 3) (HasSmoothBoundary.boundaryModel (𝓡∂ 4)) F z v)
          (mfderiv (𝓡 3) (HasSmoothBoundary.boundaryModel (𝓡∂ 4)) F z w) =
        h.inner z v w := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  dsimp only
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hs (z : Y) : (z, (0 : ℝ)) ∈ c.source := hsrc ⟨mem_univ z, h0⟩
  have hfront := frontier_productNeckDomain c hε hsrc hK hside hfr
  let F := C.boundaryDiffeomorphOfCylinder hK c 0 hs hfront
  have hF (z : Y) : (F z).val.val = c (z, 0) := rfl
  refine ⟨F, hF, ?_, ?_⟩
  · apply C.boundaryDiffeomorph_preservesOrientation_of_cylinder_radial_pos
      g o h oY c 0 hs hpos F hF
    intro z
    let f : M → ℝ := fun y => (c.symm y).2
    have ht := c.map_source (hs z)
    have hi := c.symm.mdifferentiableAt (by simp) ht
    have hfd : MDifferentiableAt (𝓡 4) 𝓘(ℝ) f (c (z, 0)) := mdifferentiableAt_snd.comp _ hi
    have hd : mfderiv (𝓡 4) 𝓘(ℝ) f (c (z, 0)) =
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).comp
          (mfderiv (𝓡 4) ((𝓡 3).prod 𝓘(ℝ)) c.symm (c (z, 0))) := by
      change mfderiv (𝓡 4) 𝓘(ℝ) (Prod.snd ∘ c.symm) (c (z, 0)) = _
      rw [mfderiv_comp _ mdifferentiableAt_snd hi, mfderiv_snd]
      rfl
    have hne : mfderiv (𝓡 4) 𝓘(ℝ) f (c (z, 0)) ≠ 0 := by
      let Q := (c.symm.isLocalDiffeomorphAt (𝓡 4) ((𝓡 3).prod 𝓘(ℝ)) ∞ ht).mfderivToContinuousLinearEquiv
        (by simp)
      obtain ⟨v, hv⟩ := Q.surjective (0, (1 : ℝ))
      intro hzero
      have h' := congrArg (fun A => A v) hd
      rw [hzero] at h'
      change 0 = (Q v).2 at h'
      rw [hv] at h'
      norm_num at h'
    have hmax : IsLocalMax (f ∘ (Subtype.val : K → M)) (F z).val := by
      let V := c '' (univ ×ˢ Ioo (-ε) ε)
      have hV : IsOpen V := c.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        (isOpen_univ.prod isOpen_Ioo) hsrc
      have hxV : ((F z).val : M) ∈ V := ⟨(z, 0), ⟨mem_univ _, h0⟩, (hF z).symm⟩
      have hnhds : (Subtype.val : K → M) ⁻¹' V ∈ 𝓝 (F z).val :=
        continuous_subtype_val.continuousAt.preimage_mem_nhds (hV.mem_nhds hxV)
      filter_upwards [hnhds] with y hy
      obtain ⟨w, hw, hwy⟩ := hy
      have hfy : f y.val = w.2 := by
        change (c.symm y.val).2 = w.2
        rw [← hwy]
        exact congrArg Prod.snd (c.left_inv (hsrc hw))
      have hfx : f (F z).val.val = 0 := by
        change (c.symm (F z).val.val).2 = 0
        rw [hF z]
        exact congrArg Prod.snd (c.left_inv (hs z))
      change f y.val ≤ f (F z).val.val
      rw [hfy, hfx]
      have hyK := y.property
      rw [← hwy] at hyK
      exact (hside w.1 w.2 hw.2).mp hyK
    have hν := C.inclusion_outwardNormal_eq_levelSetOutwardNormal g (F z) f
      (by rw [hF z]; exact hfd) (by rw [hF z]; exact hne) hmax
    rw [hν, hF z]
    have hgrad : 0 < normGradSqFun g f (c (z, 0)) :=
      lt_of_le_of_ne (normGradSqFun_nonneg g f (c (z, 0)))
        (Ne.symm (mt normGradSqFun_eq_zero_iff.mp hne))
    have he := congrArg (fun A => A (levelSetOutwardNormal g f (c (z, 0)))) hd
    have hdn := mvfderiv_levelSetOutwardNormal g f (c (z, 0))
    change (mfderiv (𝓡 4) 𝓘(ℝ) f (c (z, 0)) (levelSetOutwardNormal g f (c (z, 0)))) = _ at hdn
    rw [he] at hdn
    change (mfderiv (𝓡 4) ((𝓡 3).prod 𝓘(ℝ)) c.symm (c (z, 0))
      (levelSetOutwardNormal g f (c (z, 0)))).2 = _ at hdn
    exact hdn.symm ▸ Real.sqrt_pos.mpr hgrad
  · intro z v w
    have hGd : MDifferentiableAt (𝓡 3) (HasSmoothBoundary.boundaryModel (𝓡∂ 4)) F z :=
      F.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have hincl : MDifferentiableAt (HasSmoothBoundary.boundaryModel (𝓡∂ 4)) (𝓡∂ 4)
        (boundaryInclusion (𝓡∂ 4) K) (F z) :=
      boundaryInclusion_contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have hval : MDifferentiableAt (𝓡∂ 4) (𝓡 4) (Subtype.val : K → M) (F z).val :=
      C.contMDiff_subtype_val.contMDiffAt.mdifferentiableAt (by simp)
    have hc : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) c (z, 0) :=
      c.mdifferentiableAt (by simp) (hs z)
    have hemb : MDifferentiableAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ)) (fun z' : Y => (z', (0 : ℝ))) z :=
      mdifferentiableAt_id.prodMk mdifferentiableAt_const
    have hembd : ∀ u : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) ((𝓡 3).prod 𝓘(ℝ))
        (fun z' : Y => (z', (0 : ℝ))) z u = (u, 0) := by
      intro u
      have h := ((hasMFDerivAt_id (I := 𝓡 3) z).prodMk
        (hasMFDerivAt_const (I := 𝓡 3) (I' := 𝓘(ℝ)) (0 : ℝ) z)).mfderiv
      exact (congrArg (fun L => L u) h).trans rfl
    have hfun : ((Subtype.val : K → M) ∘ boundaryInclusion (𝓡∂ 4) K) ∘ F =
        c ∘ (fun z' : Y => (z', (0 : ℝ))) := by
      funext z'
      exact hF z'
    have hkey : ∀ u : EuclideanSpace ℝ (Fin 3),
        mfderiv (𝓡∂ 4) (𝓡 4) (Subtype.val : K → M) (F z).val
          (boundaryInclusionMfderiv (F z)
            (mfderiv (𝓡 3) (HasSmoothBoundary.boundaryModel (𝓡∂ 4)) F z u)) =
        mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) c (z, 0) (u, 0) := by
      intro u
      have h1 := mfderiv_comp_apply z (hval.comp _ hincl) hGd u
      have h2 := mfderiv_comp_apply (F z) hval hincl
        (mfderiv (𝓡 3) (HasSmoothBoundary.boundaryModel (𝓡∂ 4)) F z u)
      have h3 := mfderiv_comp_apply z hc hemb u
      have hfd : mfderiv (𝓡 3) (𝓡 4)
          (((Subtype.val : K → M) ∘ boundaryInclusion (𝓡∂ 4) K) ∘ F) z =
          mfderiv (𝓡 3) (𝓡 4) (c ∘ (fun z' : Y => (z', (0 : ℝ)))) z := by
        rw [hfun]
      exact h2.symm.trans (h1.symm.trans ((congrArg (fun L => L u) hfd).trans
        (h3.trans (by rw [hembd]))))
    rw [inducedMetric_inner_apply]
    have hK' := C.inducedMetric_inner g (F z).val
    dsimp only at hK'
    rw [hK', hkey, hkey]
    have hmove : ∀ a : M, a = c (z, 0) →
        g.inner a (mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) c (z, 0) (v, 0))
          (mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) c (z, 0) (w, 0)) =
        g.inner (c (z, 0)) (mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) c (z, 0) (v, 0))
          (mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) c (z, 0) (w, 0)) := by
      rintro a rfl
      rfl
    rw [hmove _ (hF z), hiso z (v, 0) (w, 0)]
    refine (Collar.productMetric_inner h (z, 0) (v, 0) (w, 0)).trans ?_
    change h.inner z v w + 0 * 0 = h.inner z v w
    rw [mul_zero, add_zero]


/-- **G0 assembled: a product-neck domain in a closed manifold is a compact smooth domain.**
In a compact `M`, `K` is compact, `frontier K = c(Y × {0})`, `K` has a smooth boundary atlas whose
boundary points are `c(Y × {0})`, `c` maps `Y × (-ε, 0]` into `K` and `Y × (0, ε)` off `K`, and
for that atlas `z ↦ c(z, 0)` is an orientation-preserving (outward-first) isometric
diffeomorphism `(Y, h, o_Y) ≃ ∂K`. -/
theorem productNeckDomain_structure [CompactSpace M]
    (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞) {ε : ℝ} (hε : 0 < ε)
    (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source) {K : Set M} (hK : IsClosed K)
    (hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0))
    (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
    (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
    (hpos : ∀ z : Y, Orientation.map (Fin 4)
      ((c.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞
        (hsrc ⟨mem_univ z, by linarith, hε⟩)).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv
        ((timeFirstOrientation h oY).orientation (z, 0)) = o.orientation (c (z, 0)))
    (hiso : ∀ (z : Y) (v w : EuclideanSpace ℝ (Fin 3) × ℝ),
      g.inner (c (z, 0)) (mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) c (z, 0) v)
        (mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) c (z, 0) w) =
        (Collar.productMetric h).inner (z, 0) v w) :
    IsCompact K ∧ frontier K = range (fun z : Y => c (z, 0)) ∧
      ((∀ z t, t ∈ Ioc (-ε) 0 → c (z, t) ∈ K) ∧ (∀ z t, t ∈ Ioo 0 ε → c (z, t) ∉ K)) ∧
      ∃ C : SmoothBoundaryAtlas (𝓡 4) 4 K,
        (∀ x : K, C.ambientChart x x.val 0 = 0 ↔ x.val ∈ range (fun z : Y => c (z, 0))) ∧
        let _ := C.toChartedSpace
        let _ := C.isManifold
        ∃ F : Y ≃ₘ⟮𝓡 3, HasSmoothBoundary.boundaryModel (𝓡∂ 4)⟯ BoundaryManifold (𝓡∂ 4) K,
          (∀ z, (F z).val.val = c (z, 0)) ∧
          F.preservesOrientation oY (boundaryOrientation (C.inducedMetric g) (C.orientation o)) ∧
          ∀ z (v w : EuclideanSpace ℝ (Fin 3)),
            (inducedMetric (C.inducedMetric g)).inner (F z)
              (mfderiv (𝓡 3) (HasSmoothBoundary.boundaryModel (𝓡∂ 4)) F z v)
              (mfderiv (𝓡 3) (HasSmoothBoundary.boundaryModel (𝓡∂ 4)) F z w) =
            h.inner z v w := by
  obtain ⟨C, hC⟩ := exists_smoothBoundaryAtlas_productNeckDomain c hε hsrc hK hside hfr
  exact ⟨hK.isCompact, frontier_productNeckDomain c hε hsrc hK hside hfr,
    productNeckDomain_collar c hside, C, hC,
    exists_boundaryDiffeomorph_productNeckDomain c hε hsrc hK hside hfr C g o h oY hpos hiso⟩

end ProductNeckDomain

end IndexTheory
