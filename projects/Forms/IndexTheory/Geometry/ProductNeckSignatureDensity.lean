import IndexTheory.Geometry.CollarNeckVolume
import IndexTheory.Geometry.ProductCollarSignatureDensity
import DifferentialGeometry.Geometry.Curvature.Product
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Curvature.Coordinates.RiemannTensorBridge

/-!
# The signature density vanishes along an isometric product neck

If `c : Y × (−ε, ε) → M` is an isometry from `h + ds²` to `g`, the curvature of `g` at `c(y, s)`
is that of the product metric (naturality of the curvature under local diffeomorphisms), which
annihilates the unit vector `∂_s`. Hence `L₁(g) = 0` on the neck.
-/

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

namespace IndexTheory

namespace Collar

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]

/-- `productMetric h` is the Riemannian product `h × ds²`. -/
theorem productMetric_eq_prod (h : SmoothRiemannianMetric (𝓡 3) Y) :
    productMetric h = h.prod (euclideanMetric (E := ℝ)) := by
  apply SmoothRiemannianMetric.ext_inner
  intro p v w
  rw [productMetric_inner, SmoothRiemannianMetric.prod_inner]
  congr 1
  change v.2 * w.2 = @inner ℝ ℝ _ v.2 w.2
  simp [mul_comm]

/-- **`L₁ = 0` along an isometric product neck.** -/
theorem metricSignatureDensity4_neck_eq_zero
    (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞)
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
    (h : SmoothRiemannianMetric (𝓡 3) Y) (V : TopologicalSpace.Opens (Y × ℝ))
    (hV : (V : Set (Y × ℝ)) ⊆ c.source)
    (hiso : ∀ p ∈ (V : Set (Y × ℝ)), ∀ v w : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p,
      g.inner (c p) (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c p v)
        (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c p w) = (productMetric h).inner p v w)
    {p : Y × ℝ} (hp : p ∈ (V : Set (Y × ℝ))) :
    metricSignatureDensity4 g o (c p) = 0 := by
  set f : V → M := fun q => c q with hfdef
  have hf : IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ f :=
    DifferentialGeometry.isLocalDiffeomorph_restrict_open V
      fun q => c.isLocalDiffeomorphAt _ _ ∞ (hV q.2)
  have hdf : ∀ q : V, mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) f q =
      mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c (q : Y × ℝ) := fun q => by
    have h1 : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c (q : Y × ℝ) :=
      (c.contMDiffOn.contMDiffAt (c.open_source.mem_nhds (hV q.2))).mdifferentiableAt (by simp)
    have := h1.hasMFDerivAt.comp q (hasMFDerivAt_subtype_val (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) V q)
    refine this.mfderiv.trans ?_
    ext v
    rfl
  set P := h.prod (euclideanMetric (E := ℝ)) with hP
  have hmetric : localPullMetric g f hf = P.restrictOpen V := by
    apply SmoothRiemannianMetric.ext_inner
    intro q v w
    rw [localPullMetric_inner, SmoothRiemannianMetric.restrictOpen_inner, hdf q, hP,
      ← productMetric_eq_prod]
    exact hiso q q.2 v w
  set q : V := ⟨p, hp⟩
  -- the differential of `c` at `p` is onto
  have hpS : p ∈ c.source := hV hp
  set e := (c.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ hpS).mfderivToContinuousLinearEquiv
    (by simp)
  have he : ∀ v, e v = mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c p v := fun v => rfl
  -- the curvature of `g` at `c p`, read through `c`
  have hR : ∀ X₁ Y₁ Z₁ W₁ : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p,
      metricRm04StandardAt g (c p) (e X₁) (e Y₁) (e Z₁) (e W₁) =
        P.inner p W₁ (riemannOp (cov := LeviCivita P) p X₁ Y₁ Z₁) := fun X₁ Y₁ Z₁ W₁ => by
    have h1 := metricRm04StandardAt_localPullMetric g f hf q X₁ Y₁ Z₁ W₁
    have hval : mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Subtype.val : V → Y × ℝ) q =
        ContinuousLinearMap.id ℝ _ :=
      (hasMFDerivAt_subtype_val (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) V q).mfderiv
    have h4 := metricRm04StandardAt_restrictOpen P V q X₁ Y₁ Z₁ W₁
    rw [hval] at h4
    have h3 : metricRm04StandardAt (localPullMetric g f hf) q X₁ Y₁ Z₁ W₁ =
        metricRm04StandardAt P p X₁ Y₁ Z₁ W₁ := by
      rw [hmetric]
      exact h4
    simp only [hdf q] at h1
    rw [← rm04_eq_inner_riem, ← h3, h1]
    rfl
  have hT : g.inner (c p) (e ((0, 1) : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p))
      (e ((0, 1) : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p)) = 1 := by
    refine (hiso p hp (0, 1) (0, 1)).trans ((productMetric_inner h p (0, 1) (0, 1)).trans ?_)
    change (h.inner p.1 (0 : TangentSpace (𝓡 3) p.1)) (0 : TangentSpace (𝓡 3) p.1) + 1 * 1 = 1
    simp
  refine metricSignatureDensity4_eq_zero_of_rm04_third_unit g o (c p) _ hT fun a b d => ?_
  obtain ⟨a', rfl⟩ := e.surjective a
  obtain ⟨b', rfl⟩ := e.surjective b
  obtain ⟨d', rfl⟩ := e.surjective d
  rw [← metricRm04StandardAt_apply]
  refine (hR a' b' (0, 1) d').trans ?_
  rw [riemannOp_productReal_vertical_eq_zero h p a' b' 1]
  simp

end Collar

end IndexTheory
