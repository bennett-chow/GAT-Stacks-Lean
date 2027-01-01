/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Algebra.Group.AffineAction
import RicciFlow.Geometry.LieGroup.AffineQuotient

/-! # Almost-flat metrics from actual affine subgroups

Finite index of the chosen projection kernel supplies a finite projection-image group, whose smooth
automorphism action is derived from the original smooth affine action. Neither
a splitting nor a separately supplied finite action is required by the converse.
The automorphism action may be nonfaithful. For the canonical affine group use
`A = MulAut G` and `ρ = MonoidHom.id _`; its kernel is exactly all translations.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry SemidirectProduct
open scoped Manifold ContDiff

namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {A : Type*} [Group A] {ρ : A →* MulAut G} (Γ : Subgroup (G ⋊[ρ] A))

/-- Smoothness of an affine action map implies smoothness of its linear part. -/
theorem contMDiff_linearPart_of_affineAction [ContMDiffConstSMul I ∞ Γ G] (γ : Γ) :
    ContMDiff I I ∞ (ρ (γ : G ⋊[ρ] A).right) := by
  have h := (contMDiff_const (c := (γ : G ⋊[ρ] A).left⁻¹)).mul
    (contMDiff_const_smul (I := I) (n := ∞) γ)
  have heq : (fun x : G => (γ : G ⋊[ρ] A).left⁻¹ * (γ • x)) =
      ρ (γ : G ⋊[ρ] A).right := by
    funext x
    change (γ : G ⋊[ρ] A).left⁻¹ *
      ((γ : G ⋊[ρ] A).left * ρ (γ : G ⋊[ρ] A).right x) = _
    simp only [inv_mul_cancel_left]
  change ContMDiff I I ∞ (fun x : G => (γ : G ⋊[ρ] A).left⁻¹ * (γ • x)) at h
  rwa [heq] at h

variable [FiniteDimensional ℝ E] [T2Space G] [LocallyCompactSpace G] [I.Boundaryless]
  [ConnectedSpace G]
  [ProperlyDiscontinuousSMul Γ G] [ContinuousConstSMul Γ G] [IsCancelSMul Γ G]
  [ContMDiffConstSMul I ∞ Γ G] [(translationKernel Γ).FiniteIndex]
  [CompactSpace (MulAction.orbitRel.Quotient Γ G)]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)
variable [LieRing.IsNilpotent (GroupLieAlgebra I G)]

/-- The independent converse directly from an actual affine subgroup with finite
translation index. The finite group and its invariant metrics are constructed. -/
theorem exists_almostFlatBound_affineSubgroup {ε : ℝ} (hε : 0 < ε) :
    ∃ metric : SmoothRiemannianMetric I (MulAction.orbitRel.Quotient Γ G),
      metric.AlmostFlatBound ε := by
  let f : Γ →* A := rightHom.comp Γ.subtype
  let : Finite f.range := Finite.of_equiv (Γ ⧸ f.ker)
    (QuotientGroup.quotientKerEquivRange f).toEquiv
  let τ : f.range →* MulAut G := ρ.comp f.range.subtype
  have hτ : ∀ b, ContMDiff I I ∞ (τ b) := by
    intro b
    obtain ⟨γ, hγ⟩ := b.property
    change ContMDiff I I ∞ (ρ (b : A))
    rw [← hγ]
    exact contMDiff_linearPart_of_affineAction Γ γ
  apply exists_almostFlatBound_affineQuotient τ hτ _ hε
  intro γ
  exact ⟨(γ : G ⋊[ρ] A).left, f.rangeRestrict γ, fun _ => rfl⟩

/-- Transfer the actual affine-subgroup converse to a diffeomorphic smooth manifold. -/
theorem exists_almostFlatBound_of_diffeomorph_affineSubgroup
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [T2Space M]
    (Φ : M ≃ₘ⟮J, I⟯ MulAction.orbitRel.Quotient Γ G) {ε : ℝ} (hε : 0 < ε) :
    ∃ metric : SmoothRiemannianMetric J M, metric.AlmostFlatBound ε := by
  obtain ⟨metric, hmetric⟩ := exists_almostFlatBound_affineSubgroup (I := I) Γ hε
  exact ⟨Diffeomorph.pullbackMetricCross metric Φ, hmetric.pullback Φ⟩

end LieGroup
