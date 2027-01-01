import IndexTheory.Topology.BoundaryImageHalf
import IndexTheory.Geometry.OddSignatureKernelBetti3

/-!
# The number of limiting values: `h_ev = rank(H*(K) → H*(∂K))`

* `finrank_ssetCohomology_eq_of_homeomorph`: homeomorphism invariance of real singular Betti numbers.
* `sum_finrank_range_restrict_eq_kernelDimEven`: for `Y ≃ₜ ∂K`,
  `Σ_{k ≤ 3} rank(Hᵏ(K) → Hᵏ(∂K)) = kernelDimEven h oY` (`= b₀(Y) + b₂(Y)`).
-/

noncomputable section

open CategoryTheory
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.SingularPair
open scoped Manifold ContDiff

namespace IndexTheory

open DeRham

/-- **Real singular cohomology is a homeomorphism invariant** (dimension form). -/
theorem finrank_ssetCohomology_eq_of_homeomorph {X Z : Type} [TopologicalSpace X]
    [TopologicalSpace Z] (e : X ≃ₜ Z) (k : ℕ) :
    Module.finrank ℝ (ssetCohomology (TopCat.toSSet.obj (TopCat.of X)) k) =
      Module.finrank ℝ (ssetCohomology (TopCat.toSSet.obj (TopCat.of Z)) k) := by
  let f : TopCat.of X ⟶ TopCat.of Z := TopCat.ofHom ⟨e, e.continuous⟩
  let g : TopCat.of Z ⟶ TopCat.of X := TopCat.ofHom ⟨e.symm, e.symm.continuous⟩
  have hfg : f ≫ g = 𝟙 _ := by
    ext x
    exact e.symm_apply_apply x
  have hgf : g ≫ f = 𝟙 _ := by
    ext x
    exact e.apply_symm_apply x
  refine (LinearEquiv.ofLinearMap (ssetCohomologyPullback (TopCat.toSSet.map g) k)
    (ssetCohomologyPullback (TopCat.toSSet.map f) k) ?_ ?_).finrank_eq
  · refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, LinearMap.id_apply, ← ssetCohomologyPullback_comp,
      ← Functor.map_comp, hgf, CategoryTheory.Functor.map_id, ssetCohomologyPullback_id]
  · refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, LinearMap.id_apply, ← ssetCohomologyPullback_comp,
      ← Functor.map_comp, hfg, CategoryTheory.Functor.map_id, ssetCohomologyPullback_id]

section LimitingValueCount

variable {K : Type} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 4) K]
  [IsManifold (𝓡∂ 4) ∞ K] [T2Space K] [CompactSpace K]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

/-- **`h_ev` is the rank of `H*(K) → H*(∂K)`.** If `Y ≃ₜ ∂K`, then
`Σ_{k ≤ 3} rank(Hᵏ(K; ℝ) → Hᵏ(∂K; ℝ)) = dim ker B_ev(Y) = b₀(Y) + b₂(Y)`. -/
theorem sum_finrank_range_restrict_eq_kernelDimEven (o : ManifoldOrientation (𝓡∂ 4) K 4)
    (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
    (e : Y ≃ₜ (𝓡∂ 4).boundary K) :
    ∑ k ∈ Finset.range 4, Module.finrank ℝ (LinearMap.range
        (ssetCohomologyPullback (pair (TopCat.of K) ((𝓡∂ 4).boundary K)).hom k)) =
      kernelDimEven h oY := by
  rw [sum_finrank_range_restrict o, kernelDimEven_eq_singularBetti h oY,
    finrank_ssetCohomology_eq_of_homeomorph e 0, finrank_ssetCohomology_eq_of_homeomorph e 2]
  rfl

end LimitingValueCount

end IndexTheory
