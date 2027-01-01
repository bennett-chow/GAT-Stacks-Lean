import IndexTheory.Topology.BoundaryFundamentalClass

/-!
# Oriented balls avoid the boundary

The image of an oriented ball parametrization of a manifold with boundary lies in the interior:
the first half-space coordinate of the chart composed with the parametrization is nonnegative,
so a boundary point would be a local minimum with zero derivative, contradicting invertibility
of the derivative. The ball normalizations of the relative fundamental class therefore hold
without an interior hypothesis.
-/
open scoped Manifold ContDiff Topology

noncomputable section

namespace IndexTheory.Topology

open Set TopologicalSpace CategoryTheory Filter
open DifferentialGeometry DifferentialGeometry.Topology IndexTheory.DeRham

section BallMissesBoundary

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {o : ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1)}

/-- **An oriented ball parametrization misses the boundary.** Its derivative is invertible, so
the first half-space coordinate of `chart ∘ ψ` (which is `≥ 0` everywhere and `= 0` at a boundary
point) cannot have a minimum on the domain. -/
theorem orientedBallParam_notMem_boundary (ψ : OrientedBallParam n o) {y : Fin (n + 1) → ℝ}
    (hy : y ∈ ψ.domain) : ψ.toFun y ∉ (𝓡∂ (n + 1)).boundary M := by
  intro hb
  have hfr : extChartAt (𝓡∂ (n + 1)) (ψ.toFun y) (ψ.toFun y) ∈
      frontier (range (𝓡∂ (n + 1))) := hb
  rw [frontier_range_modelWithCornersEuclideanHalfSpace] at hfr
  let p : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hf := p.hasFDerivAt.comp y (hasFDerivAt_extChart_comp ψ hy)
  have hmin : IsLocalMin (p ∘ (extChartAt (𝓡∂ (n + 1)) (ψ.toFun y) ∘ ψ.toFun)) y := by
    refine Filter.Eventually.of_forall fun z => ?_
    have h1 : (0 : ℝ) ≤ (extChartAt (𝓡∂ (n + 1)) (ψ.toFun y) (ψ.toFun z)) 0 := by
      rw [extChartAt_coe]
      exact (chartAt (EuclideanHalfSpace (n + 1)) (ψ.toFun y) (ψ.toFun z)).property
    have h2 : (extChartAt (𝓡∂ (n + 1)) (ψ.toFun y) (ψ.toFun y)) 0 = 0 := (Set.mem_ofPred.mp hfr).symm
    exact h2.le.trans h1
  have h0 := hmin.hasFDerivAt_eq_zero hf
  obtain ⟨e, he, -⟩ := ψ.orientation_eq y hy
  obtain ⟨v, hv⟩ := e.surjective (EuclideanSpace.single 0 1)
  have h3 := congrArg (fun L : (Fin (n + 1) → ℝ) →L[ℝ] ℝ => L v) h0
  have h4 : p (e v) = 0 := by
    rw [he v]
    exact h3
  rw [hv] at h4
  simp [p] at h4

/-- The image of every closed ball of radius `≤ 1` under an oriented ball parametrization lies in
the interior. -/
theorem ballImage_subset_interior_of_le (ψ : OrientedBallParam n o) {r : ℝ} (hr : r ≤ 1) :
    ψ.ballImage r ⊆ ((𝓡∂ (n + 1)).boundary M)ᶜ :=
  ballImage_subset_interior ψ (fun _ hz => orientedBallParam_notMem_boundary ψ hz) hr

/-- **Oriented ball normalization (integral, ball level), unconditional.** -/
theorem integralRelativeFundamentalClass_ball_eq
    (o : ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1)) [T2Space M] [CompactSpace M]
    (ψ : OrientedBallParam n o) {r : ℝ} (hr : r < 1 / ((n : ℝ) + 1)) :
    integralRelativeHomologyMap (n + 1) (ContinuousMap.id M)
        (show MapsTo (ContinuousMap.id M) ((𝓡∂ (n + 1)).boundary M) (ψ.ballImage r)ᶜ from
          fun _p hp hpK => (ballImage_subset_interior_of_le ψ (hr.le.trans (by
            rw [div_le_one (by positivity)]
            linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))) hpK hp)
        (tauLocalDegree n • integralRelativeFundamentalClass o) =
      simplexRelClass n (ballSimplexM ψ) _ (ballSimplexM_facesIn ψ hr) :=
  integralRelativeFundamentalClass_ball o ψ (fun _ hz => orientedBallParam_notMem_boundary ψ hz) hr

end BallMissesBoundary

section BallMissesBoundaryFour

open DifferentialGeometry.Topology.SingularPair

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] [CompactSpace M]

/-- **Exact normalization in dimension four (integral, ball level), unconditional.** For every
positively oriented ball parametrization `ψ` and `r < 1/4`, the image of `[M, ∂M]_ℤ` in
`H_4(M, M ∖ ψ(B̄(0, r)); ℤ)` is the class of the oriented test simplex `ψ ∘ τ`. -/
theorem integralRelativeFundamentalClass_ball_four_eq (o : ManifoldOrientation (𝓡∂ 4) M 4)
    (ψ : OrientedBallParam 3 o) {r : ℝ} (hr : r < 1 / ((3 : ℕ) + 1 : ℝ)) :
    integralRelativeHomologyMap (3 + 1) (ContinuousMap.id M)
        (show MapsTo (ContinuousMap.id M) ((𝓡∂ (3 + 1)).boundary M) (ψ.ballImage r)ᶜ from
          fun _p hp hpK => (ballImage_subset_interior_of_le ψ (hr.le.trans (by
            rw [div_le_one (by positivity)]
            linarith [(Nat.cast_nonneg 3 : (0 : ℝ) ≤ 3)]))) hpK hp)
        (integralRelativeFundamentalClass (n := 3) o) =
      simplexRelClass 3 (ballSimplexM ψ) _ (ballSimplexM_facesIn ψ hr) :=
  integralRelativeFundamentalClass_ball_four o ψ
    (fun _ hz => orientedBallParam_notMem_boundary ψ hz) hr

/-- **Exact real normalization in dimension four, unconditional.** For every positively oriented
ball parametrization `ψ` of a compact oriented 4-manifold with boundary and every `r < 1/4`, the
image of `[M, ∂M]_ℝ` in `H_4(M, M ∖ ψ(B̄(0, r)); ℝ)` is the oriented ball class
`ψ.singularLocalClass r` (read in the simplicial-pair model). -/
theorem realRelativeFundamentalClass_ball_eq (o : ManifoldOrientation (𝓡∂ 4) M 4)
    (ψ : OrientedBallParam 3 o) {r : ℝ} (hr : r < 1 / ((3 : ℕ) + 1 : ℝ)) :
    SSetPair.homologyMap (pairMap (𝟙 (TopCat.of M))
        (show Set.MapsTo (𝟙 (TopCat.of M)) ((𝓡∂ 4).boundary M) (ψ.ballImage r)ᶜ from
          fun _p hp hpK => (ballImage_subset_interior_of_le ψ (hr.le.trans (by norm_num)))
            hpK hp))
        (ModuleCat.of ℝ (ULift.{0} ℝ)) (3 + 1) (realRelativeFundamentalClass (n := 3) o) =
      (DifferentialGeometry.Homology.relativeHomologySingularPairIso (TopCat.of M)
        (ψ.ballImage r)ᶜ (ModuleCat.of ℝ (ULift.{0} ℝ)) (3 + 1)).hom.hom
        (ψ.singularLocalClass r hr) :=
  realRelativeFundamentalClass_ball o ψ (fun _ hz => orientedBallParam_notMem_boundary ψ hz) hr

end BallMissesBoundaryFour

end IndexTheory.Topology
