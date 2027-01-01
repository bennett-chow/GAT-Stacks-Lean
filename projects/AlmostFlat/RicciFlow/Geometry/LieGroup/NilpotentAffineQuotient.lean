/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.AffineQuotient
import RicciFlow.Geometry.LieGroup.NilpotentTangent

/-! # The almost-flat converse for an abstractly nilpotent affine quotient

Ordinary group nilpotence supplies nilpotence of the canonical tangent algebra.
The metrics are then constructed on the given affine-action quotient, or
pulled back through the given diffeomorphism. No tangent-nilpotence assumption,
alternative quotient, splitting, or auxiliary inner product is required.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [LocallyCompactSpace G] [ConnectedSpace G]
  [Group.IsNilpotent G]
  {Γ : Type*} [Group Γ] [Finite Γ]
  {Δ : Type*} [Group Δ] [MulAction Δ G]
  [ProperlyDiscontinuousSMul Δ G] [ContinuousConstSMul Δ G] [IsCancelSMul Δ G]
  [ContMDiffConstSMul I ∞ Δ G] [CompactSpace (MulAction.orbitRel.Quotient Δ G)]

/-- Every compact free proper affine quotient of an abstractly nilpotent real
Lie group with finite smooth linear action admits arbitrarily almost-flat
metrics on its actual quotient manifold. -/
theorem exists_almostFlatBound_affineQuotient_of_isNilpotent
    (ρ : Γ →* MulAut G) (hρ : ∀ b, ContMDiff I I ∞ (ρ b))
    (haff : ∀ γ : Δ, ∃ a : G, ∃ b : Γ, ∀ x : G, γ • x = a * ρ b x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ metric : SmoothRiemannianMetric I (MulAction.orbitRel.Quotient Δ G),
      metric.AlmostFlatBound ε := by
  let _ := tangent_isNilpotent_of_isNilpotent (I := I) (G := G)
  exact exists_almostFlatBound_affineQuotient ρ hρ haff hε

/-- The same classical affine-quotient converse on a manifold identified by
the supplied diffeomorphism; the constructed metric uses that actual map. -/
theorem exists_almostFlatBound_of_diffeomorph_affineQuotient_of_isNilpotent
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [T2Space M]
    (ρ : Γ →* MulAut G) (hρ : ∀ b, ContMDiff I I ∞ (ρ b))
    (haff : ∀ γ : Δ, ∃ a : G, ∃ b : Γ, ∀ x : G, γ • x = a * ρ b x)
    (Φ : M ≃ₘ⟮J, I⟯ MulAction.orbitRel.Quotient Δ G) {ε : ℝ} (hε : 0 < ε) :
    ∃ metric : SmoothRiemannianMetric J M, metric.AlmostFlatBound ε := by
  obtain ⟨metric, hmetric⟩ :=
    exists_almostFlatBound_affineQuotient_of_isNilpotent ρ hρ haff hε
  exact ⟨Diffeomorph.pullbackMetricCross metric Φ, hmetric.pullback Φ⟩

end LieGroup
