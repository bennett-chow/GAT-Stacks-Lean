import IndexTheory.Geometry.CompactProductCollarAssembly

/-!
# The double: the interface between D1–D4 (construction) and D5/D6 (use)

`ClosedExtension g o U` packages a closed oriented Riemannian four-manifold `D` together with a
partial diffeomorphism `j : M ⇢ D` with source `U` that is an isometry (`j^* g_D = g`) and preserves
orientation (`j_* o = o_D`).

`DoubleExists` is the statement that D1–D4 prove: every compact product-neck domain `K ⊆ M`
(neck `c : Y × (−ε, ε) → M` with `c(z, t) ∈ K ↔ t ≤ 0`, isometric from `h + dt²` and carrying the
time-first orientation to `o`) has a closed extension with source `interior K`; this is the double
`K ∪_∂ K`, with `j` the inclusion of the positive copy.
-/

noncomputable section

open Set Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace IndexTheory

namespace NeckDouble

/-- **A closed isometric extension** of `(M, g, o)` on the open set `U`. -/
structure ClosedExtension {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4) (U : Set M) where
  /-- The closed manifold. -/
  D : Type
  [tD : TopologicalSpace D]
  [cD : ChartedSpace (EuclideanSpace ℝ (Fin 4)) D]
  [mD : IsManifold (𝓡 4) ∞ D]
  [t2D : T2Space D]
  [kD : CompactSpace D]
  /-- Its metric. -/
  gD : SmoothRiemannianMetric (𝓡 4) D
  /-- Its orientation. -/
  oD : ManifoldOrientation (𝓡 4) D 4
  /-- The embedding. -/
  j : PartialDiffeomorph (𝓡 4) (𝓡 4) M D ∞
  source_eq : j.source = U
  isometry : ∀ x ∈ j.source, ∀ v w : TangentSpace (𝓡 4) x,
    gD.inner (j x) (mfderiv (𝓡 4) (𝓡 4) j x v) (mfderiv (𝓡 4) (𝓡 4) j x w) = g.inner x v w
  orientation : ∀ x (hx : x ∈ j.source), Orientation.map (Fin 4)
    ((j.isLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ hx).mfderivToContinuousLinearEquiv
      (by simp)).toLinearEquiv (o.orientation x) = oD.orientation (j x)

attribute [instance] ClosedExtension.tD ClosedExtension.cD ClosedExtension.mD ClosedExtension.t2D
  ClosedExtension.kD

/-- **The double exists** (statement; proved by D1–D4). -/
def DoubleExists : Prop :=
  ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold (𝓡 4) ∞ M] [T2Space M] {K : Set M}
    {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞) {ε : ℝ} (_hε : 0 < ε)
    (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source) (_hK : IsCompact K) (_hne : K.Nonempty)
    (_hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0))
    (_hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
    (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
    (_hor : ∀ z t (ht : t ∈ Ioo (-ε) 0), Orientation.map (Fin 4)
      ((c.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞
        (hsrc ⟨mem_univ z, ht.1, ht.2.trans _hε⟩)).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv
        ((timeFirstOrientation h oY).orientation (z, t)) = o.orientation (c (z, t)))
    (_hiso : ∀ p ∈ (univ ×ˢ Ioo (-ε) ε : Set (Y × ℝ)), ∀ v w : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p,
      g.inner (c p) (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c p v)
        (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c p w) = (Collar.productMetric h).inner p v w),
    Nonempty (ClosedExtension g o (interior K))

end NeckDouble

end IndexTheory
