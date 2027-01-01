/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.CoframeCoverSphere
import RicciFlow.Geometry.LieGroup.SmallLogCriterion

/-! # Nilpotence from a small actual coframe quotient

The coframe quotient supplies every sphere approximation by actual short
paths. Its covering fibers are discrete, so the logarithmic commutator
contraction and Lie-span criterion apply without a supplied lattice estimate.
Both the canonical Lie algebra and the connected group are nilpotent.
-/

noncomputable section
open DifferentialGeometry Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [I.Boundaryless] [ConnectedSpace G]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ P K} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M]
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

/-- A sufficiently small actual coframe quotient forces nilpotence. Fiber
discreteness follows from the covering, while actual short paths supply all
small logarithms required by the Lie-span criterion. -/
theorem isNilpotent_of_small_coframe_cover
    (p : G → M) (hp : ContMDiff I J ∞ p) (hcover : IsCoveringMap p)
    (omega : ∀ q : M, TangentSpace J q ≃L[ℝ] E)
    (homega : ContMDiff J (J.prod 𝓘(ℝ, P →L[ℝ] E)) ∞
      (fun q => (⟨q, (omega q).toContinuousLinearMap⟩ : Bundle.TotalSpace (P →L[ℝ] E)
        (fun q => TangentSpace J q →L[ℝ] E))))
    (hcoframe : ∀ g : G,
      (omega (p g)).toContinuousLinearMap.comp (mfderiv I J p g) =
        (leftTranslateTangentEquiv (I := I) g).symm.toContinuousLinearMap)
    (Γ : Subgroup G) (hfiber : ∀ g : G, g ∈ Γ ↔ p g = p 1)
    {r D : ℝ} (hr : 0 < r)
    (hbracket : ‖tangentBracket (I := I) (G := G)‖ * r ≤ 1 / 64)
    (hradius : ‖tangentBracket (I := I) (G := G)‖ * r <
      InnerProductSpace.operatorExpRadius (Module.finrank ℝ E))
    (hdiam : ∀ q : M,
      riemannianEDistOf (SmoothRiemannianMetric.ofCoframe omega homega) q (p 1) ≤
        ENNReal.ofReal D)
    (hD : D < r / 8) :
    LieRing.IsNilpotent (GroupLieAlgebra I G) ∧ Group.IsNilpotent G := by
  have hset : (Γ : Set G) = p ⁻¹' {p 1} := by
    ext g
    exact hfiber g
  have hdisc : DiscreteTopology (p ⁻¹' {p 1}) := (hcover (p 1)).discreteTopology_fiber
  rw [← hset] at hdisc
  let : DiscreteTopology Γ := hdisc
  apply isNilpotent_of_small_log_sphere_approximation Γ le_rfl hr
    (show 0 < r / 2 by positivity) hbracket hradius
  intro x hx
  obtain ⟨y, hy, hΓy, hxy⟩ := small_log_sphere_approximation_of_coframe_cover
    p hp hcover omega homega hcoframe Γ hfiber hr (by linarith only [hbracket]) hdiam hD x hx
  exact ⟨y, hy.le, hΓy, hxy.trans (by linarith only [hr])⟩

/-- In the actual coframe metric of radius at most two, the displayed
positive dimension-only bracket bound implies nilpotence without any further
rescaling. The proof uses logarithmic radius 32 in the original model norm. -/
theorem isNilpotent_of_bounded_coframe_cover
    (p : G → M) (hp : ContMDiff I J ∞ p) (hcover : IsCoveringMap p)
    (omega : ∀ q : M, TangentSpace J q ≃L[ℝ] E)
    (homega : ContMDiff J (J.prod 𝓘(ℝ, P →L[ℝ] E)) ∞
      (fun q => (⟨q, (omega q).toContinuousLinearMap⟩ : Bundle.TotalSpace (P →L[ℝ] E)
        (fun q => TangentSpace J q →L[ℝ] E))))
    (hcoframe : ∀ g : G,
      (omega (p g)).toContinuousLinearMap.comp (mfderiv I J p g) =
        (leftTranslateTangentEquiv (I := I) g).symm.toContinuousLinearMap)
    (Γ : Subgroup G) (hfiber : ∀ g : G, g ∈ Γ ↔ p g = p 1)
    (hbracket : ‖tangentBracket (I := I) (G := G)‖ ≤
      min (1 / 4096) (InnerProductSpace.operatorExpRadius (Module.finrank ℝ E) / 64))
    (hdiam : ∀ q : M,
      riemannianEDistOf (SmoothRiemannianMetric.ofCoframe omega homega) q (p 1) ≤
        ENNReal.ofReal 2) :
    LieRing.IsNilpotent (GroupLieAlgebra I G) ∧ Group.IsNilpotent G := by
  have hsmall := hbracket.trans (min_le_left _ _)
  have hreach := hbracket.trans (min_le_right _ _)
  have hpos := InnerProductSpace.operatorExpRadius_pos (Module.finrank ℝ E)
  exact isNilpotent_of_small_coframe_cover p hp hcover omega homega hcoframe Γ hfiber
    (r := 32) (D := 2) (by norm_num) (by linarith only [hsmall])
    (by linarith only [hreach, hpos]) hdiam (by norm_num)

end LieGroup
