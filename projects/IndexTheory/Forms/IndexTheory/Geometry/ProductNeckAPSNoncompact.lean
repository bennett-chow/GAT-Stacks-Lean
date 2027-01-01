import IndexTheory.Geometry.ProductNeckAPS
import IndexTheory.Geometry.ProductNeckDomain
import IndexTheory.Geometry.ProductNeckDoubleInterface
import IndexTheory.Geometry.PartialIsometrySignatureDensity
import IndexTheory.Geometry.BoundarySignatureTransport

/-!
# The product-neck APS theorem on a non-compact manifold, through the double

Let `K ⊆ M` be a compact product-neck domain (neck `c`, width `ε`) in a possibly non-compact `M`,
contained, together with its neck, in the interior of a larger compact product-neck domain `K₁`.
Given the compact theorem `B08.ProductNeckAPS` and the double `NeckDouble.DoubleExists`, transport
`K` into the closed double `D` of `K₁` along the isometric, orientation-preserving inclusion
`j : int K₁ → D`, apply the compact theorem to `j(K)` (neck `j ∘ c`), and transport back:
`σ(K) = ∫_K L₁(g) − η_ev(Y)`.
-/

noncomputable section

open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace IndexTheory

namespace NeckDouble

open IndexTheory.DeRham IndexTheory.Topology

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "IR" => (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ))

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {N : Type} [TopologicalSpace N] [ChartedSpace E4 N] [IsManifold (𝓡 4) ∞ N] [T2Space N]

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  [IsManifold (𝓡 4) ∞ N] [T2Space N] in
/-- The differential of `j ∘ c`. -/
theorem mfderiv_trans_apply (c : PartialDiffeomorph IR (𝓡 4) (Y × ℝ) M ∞)
    (j : PartialDiffeomorph (𝓡 4) (𝓡 4) M N ∞) {p : Y × ℝ} (hp : p ∈ c.source)
    (hcp : c p ∈ j.source) (v : TangentSpace IR p) :
    mfderiv IR (𝓡 4) (c.trans j) p v =
      mfderiv (𝓡 4) (𝓡 4) j (c p) (mfderiv IR (𝓡 4) c p v) := by
  have h : (c.trans j : Y × ℝ → N) = (j : M → N) ∘ c := rfl
  rw [h]
  exact mfderiv_comp_apply (I' := 𝓡 4) p (j.mdifferentiableAt (by simp) hcp)
    (c.mdifferentiableAt (by simp) hp) v

omit [T2Space M] [CompactSpace Y] [T2Space N] in
/-- The composed neck `j ∘ c` is again isometric. -/
theorem trans_isometry (c : PartialDiffeomorph IR (𝓡 4) (Y × ℝ) M ∞)
    (j : PartialDiffeomorph (𝓡 4) (𝓡 4) M N ∞) (g : SmoothRiemannianMetric (𝓡 4) M)
    (gN : SmoothRiemannianMetric (𝓡 4) N) (h : SmoothRiemannianMetric (𝓡 3) Y)
    (hj : ∀ x ∈ j.source, ∀ v w : TangentSpace (𝓡 4) x,
      gN.inner (j x) (mfderiv (𝓡 4) (𝓡 4) j x v) (mfderiv (𝓡 4) (𝓡 4) j x w) = g.inner x v w)
    {S : Set (Y × ℝ)} (hS1 : S ⊆ c.source) (hS2 : ∀ p ∈ S, c p ∈ j.source)
    (hiso : ∀ p ∈ S, ∀ v w : TangentSpace IR p,
      g.inner (c p) (mfderiv IR (𝓡 4) c p v) (mfderiv IR (𝓡 4) c p w) =
        (Collar.productMetric h).inner p v w) :
    ∀ p ∈ S, ∀ v w : TangentSpace IR p,
      gN.inner (c.trans j p) (mfderiv IR (𝓡 4) (c.trans j) p v)
        (mfderiv IR (𝓡 4) (c.trans j) p w) = (Collar.productMetric h).inner p v w := by
  intro p hp v w
  rw [mfderiv_trans_apply c j (hS1 hp) (hS2 p hp), mfderiv_trans_apply c j (hS1 hp) (hS2 p hp)]
  exact (hj (c p) (hS2 p hp) _ _).trans (hiso p hp v w)

omit [T2Space M] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [T2Space N] in
/-- The composed neck `j ∘ c` carries the orientation that `c` carries, pushed by `j`. -/
theorem trans_orientation (c : PartialDiffeomorph IR (𝓡 4) (Y × ℝ) M ∞)
    (j : PartialDiffeomorph (𝓡 4) (𝓡 4) M N ∞) (o : ManifoldOrientation (𝓡 4) M 4)
    (oN : ManifoldOrientation (𝓡 4) N 4)
    (hj : ∀ x (hx : x ∈ j.source), Orientation.map (Fin 4)
      ((j.isLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ hx).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv (o.orientation x) = oN.orientation (j x))
    {p : Y × ℝ} (hp1 : p ∈ c.source) (hp2 : c p ∈ j.source) (hp : p ∈ (c.trans j).source) (ori : Orientation ℝ (TangentSpace IR p) (Fin 4))
    (hc : Orientation.map (Fin 4)
      ((c.isLocalDiffeomorphAt IR (𝓡 4) ∞ hp1).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv ori = o.orientation (c p)) :
    Orientation.map (Fin 4)
      (((c.trans j).isLocalDiffeomorphAt IR (𝓡 4) ∞ hp).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv ori = oN.orientation (c.trans j p) := by
  have hd : (((c.trans j).isLocalDiffeomorphAt IR (𝓡 4) ∞ hp).mfderivToContinuousLinearEquiv
      (by simp)).toLinearEquiv =
      ((c.isLocalDiffeomorphAt IR (𝓡 4) ∞ hp1).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv.trans
      ((j.isLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ hp2).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv := by
    ext v
    exact mfderiv_trans_apply c j hp1 hp2 v
  erw [hd, ← DifferentialGeometry.VectorBundle.map_orientation_trans_between, hc]
  exact hj (c p) hp2

/-- **The product-neck APS theorem for a domain in a non-compact manifold**, from the compact
product-neck theorem and the double of an enclosing product-neck domain `K₁`. -/
theorem productNeckAPS_of_double (hAPS : B08.ProductNeckAPS) (hD : DoubleExists)
    [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
    (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
    -- the enclosing domain `K₁`, which is doubled
    (c₁ : PartialDiffeomorph IR (𝓡 4) (Y × ℝ) M ∞) {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hsrc₁ : univ ×ˢ Ioo (-ε₁) ε₁ ⊆ c₁.source) {K₁ : Set M} (hK₁ : IsCompact K₁)
    (hne₁ : K₁.Nonempty)
    (hside₁ : ∀ z t, t ∈ Ioo (-ε₁) ε₁ → (c₁ (z, t) ∈ K₁ ↔ t ≤ 0))
    (hfr₁ : frontier K₁ ⊆ c₁ '' (univ ×ˢ Ioo (-ε₁) ε₁))
    (hor₁ : ∀ z t (ht : t ∈ Ioo (-ε₁) 0), Orientation.map (Fin 4)
      ((c₁.isLocalDiffeomorphAt IR (𝓡 4) ∞
        (hsrc₁ ⟨mem_univ z, ht.1, ht.2.trans hε₁⟩)).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv
        ((timeFirstOrientation h oY).orientation (z, t)) = o.orientation (c₁ (z, t)))
    (hiso₁ : ∀ p ∈ (univ ×ˢ Ioo (-ε₁) ε₁ : Set (Y × ℝ)), ∀ v w : TangentSpace IR p,
      g.inner (c₁ p) (mfderiv IR (𝓡 4) c₁ p v) (mfderiv IR (𝓡 4) c₁ p w) =
        (Collar.productMetric h).inner p v w)
    -- the domain `K`
    (c : PartialDiffeomorph IR (𝓡 4) (Y × ℝ) M ∞) {ε : ℝ} (hε : 0 < ε)
    (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source) {K : Set M} (hK : IsCompact K)
    (hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0))
    (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
    (hor : ∀ z t (ht : t ∈ Ioo (-ε) 0), Orientation.map (Fin 4)
      ((c.isLocalDiffeomorphAt IR (𝓡 4) ∞
        (hsrc ⟨mem_univ z, ht.1, ht.2.trans hε⟩)).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv
        ((timeFirstOrientation h oY).orientation (z, t)) = o.orientation (c (z, t)))
    (hiso : ∀ p ∈ (univ ×ˢ Ioo (-ε) ε : Set (Y × ℝ)), ∀ v w : TangentSpace IR p,
      g.inner (c p) (mfderiv IR (𝓡 4) c p v) (mfderiv IR (𝓡 4) c p w) =
        (Collar.productMetric h).inner p v w)
    (hsub : K ⊆ interior K₁) (hneck : c '' (univ ×ˢ Ioo (-ε) ε) ⊆ interior K₁)
    (C : SmoothBoundaryAtlas (𝓡 4) 4 K) :
    let _ : MeasurableSpace M := borel M
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    (boundarySignature (C.orientation o) : ℝ) =
      (∫ x in K, metricSignatureDensity4 g o x ∂riemannianVolumeMeasure (𝓡 4) M g) -
        etaEvenReal h oY := by
  intro _ _ _ _
  obtain ⟨E⟩ := hD c₁ hε₁ hsrc₁ hK₁ hne₁ hside₁ hfr₁ g o h oY hor₁ hiso₁
  have hsrcj : E.j.source = interior K₁ := E.source_eq
  have hKs : K ⊆ E.j.source := by rw [hsrcj]; exact hsub
  have hnj : c '' (univ ×ˢ Ioo (-ε) ε) ⊆ E.j.source := by rw [hsrcj]; exact hneck
  have : BorelSpace M := ⟨rfl⟩
  set j := E.j with hj_def
  set e := j.toOpenPartialHomeomorph with he_def
  have hK'' : IsCompact ((j : M → E.D) '' K) :=
    hK.image_of_continuousOn (j.contMDiffOn_toFun.continuousOn.mono hKs)
  set c'' := c.trans j with hc''_def
  have hsrc'' : univ ×ˢ Ioo (-ε) ε ⊆ c''.source := fun p hp =>
    ⟨hsrc hp, hnj ⟨p, hp, rfl⟩⟩
  have hside'' : ∀ z t, t ∈ Ioo (-ε) ε → (c'' (z, t) ∈ (j : M → E.D) '' K ↔ t ≤ 0) := by
    intro z t ht
    rw [← hside z t ht]
    constructor
    · rintro ⟨x, hx, hxe⟩
      have hct : c (z, t) ∈ j.source := hnj ⟨(z, t), ⟨mem_univ _, ht⟩, rfl⟩
      have := j.toPartialEquiv.injOn (hKs hx) hct hxe
      exact this ▸ hx
    · intro hc
      exact ⟨_, hc, rfl⟩
  have hfr'' : frontier ((j : M → E.D) '' K) ⊆ c'' '' (univ ×ˢ Ioo (-ε) ε) := by
    have hfe : e '' frontier K = frontier (e '' K) := image_frontier_eq e hK hKs
    intro y hy
    rw [← show e '' K = (j : M → E.D) '' K from rfl, ← hfe] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨q, hq, rfl⟩ := hfr hx
    exact ⟨q, hq, rfl⟩
  obtain ⟨C'', hC''⟩ := exists_smoothBoundaryAtlas_productNeckDomain c'' hε hsrc''
    hK''.isClosed hside'' hfr''
  have hor'' : ∀ z t (ht : t ∈ Ioo (-ε) 0), Orientation.map (Fin 4)
      ((c''.isLocalDiffeomorphAt IR (𝓡 4) ∞
        (hsrc'' ⟨mem_univ z, ht.1, ht.2.trans hε⟩)).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv
        ((timeFirstOrientation h oY).orientation (z, t)) = E.oD.orientation (c'' (z, t)) :=
    fun z t ht => trans_orientation c j o E.oD E.orientation
      (hsrc ⟨mem_univ z, ht.1, ht.2.trans hε⟩)
      (hnj ⟨(z, t), ⟨mem_univ z, ht.1, ht.2.trans hε⟩, rfl⟩)
      (hsrc'' ⟨mem_univ z, ht.1, ht.2.trans hε⟩) _ (hor z t ht)
  have hiso'' := trans_isometry c j g E.gD h E.isometry hsrc
    (fun p hp => hnj ⟨p, hp, rfl⟩) hiso
  have key := hAPS c'' hε hsrc'' hK''.isClosed hside'' hfr'' C'' hC'' E.gD E.oD h oY hor'' hiso''
  have hbs := boundarySignature_eq_of_partialDiffeomorph j E.orientation C C'' hK hKs rfl
  have hint := setIntegral_signatureDensity_image j g E.gD o E.oD E.isometry E.orientation
    hK.isClosed.measurableSet hKs
  simp only at key hbs hint
  rw [hbs, key, hint]

end NeckDouble

end IndexTheory
