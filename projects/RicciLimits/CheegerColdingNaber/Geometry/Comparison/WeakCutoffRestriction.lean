/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.OriginalBallWeakCutoffData
import DifferentialGeometry.Geometry.Operator.Restriction

/-! Lower support bounds pass to the intrinsic open-submanifold metric. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian Geometry.Riemannian.VolumeComparison Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
/-- Smooth ambient lower supports give the same lower Laplacian bound for
every upper test in an open submanifold, with its actual restricted metric. -/
theorem laplacian_upper_test_restrictOpen_ge_of_lower_supports
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) {χ : M → ℝ} {D : ℝ}
    (hsupp : ∀ x ∈ U, ∃ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ x ∧ ψ x = χ x ∧
      (∀ᶠ y in 𝓝 x, ψ y ≤ χ y) ∧ -D ≤ laplacian (LeviCivita g) g ψ x)
    {x : U} {φ : U → ℝ} (hφ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ φ x)
    (hmax : IsLocalMax (fun y : U => χ (y : M) - φ y) x) :
    -D ≤ laplacian (LeviCivita (g.restrictOpen U)) (g.restrictOpen U) φ x := by
  obtain ⟨ψ, hψ, hψx, hψle, hlap⟩ := hsupp (x : M) x.property
  let ψO : U → ℝ := fun y => ψ (y : M)
  have hψO : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψO x :=
    hψ.comp x (contMDiff_subtype_val (I := I) (U := U)).contMDiffAt
  let ψ' := fun y : U => ψO y - (χ (x : M) - φ x)
  have hψ' : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ' x := hψO.sub contMDiffAt_const
  have heq : ψ' x = φ x := by dsimp only [ψ', ψO]; rw [hψx]; ring
  have hle : ∀ᶠ y in 𝓝 x, ψ' y ≤ φ y := by
    filter_upwards [continuous_subtype_val.continuousAt.eventually hψle, hmax] with y hy hm
    change χ (y : M) - φ y ≤ χ (x : M) - φ x at hm
    dsimp only [ψ', ψO]
    linarith
  have hb := laplacian_le_of_smooth_touching (g.restrictOpen U) hψ' hφ heq hle
  have hadd := laplacian_sub_at_of_contMDiffAt (LeviCivita (g.restrictOpen U))
    (g.restrictOpen U) hψO (contMDiffAt_const (c := χ (x : M) - φ x))
  change laplacian (LeviCivita (g.restrictOpen U)) (g.restrictOpen U) ψ' x = _ at hadd
  rw [hadd, laplacian_const, sub_zero] at hb
  have hr := laplacian_restrictOpen_of_contMDiffAt g U (hψ.of_le (by simp))
  change laplacian (LeviCivita (g.restrictOpen U)) (g.restrictOpen U) ψO x = _ at hr
  rw [hr] at hb
  exact hlap.trans hb

omit [I.Boundaryless] [SigmaCompactSpace M] in
/-- Restricting a supported intrinsic Lipschitz cutoff preserves compact
support and its Lipschitz constant for the actual open-submanifold distance. -/
theorem compact_lipschitz_cutoff_restrictOpen
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    {χ : M → ℝ} {K : Set M} {L : ℝ≥0}
    (hK : IsCompact K) (hKU : K ⊆ U) (hχK : tsupport χ ⊆ interior K)
    (hχ : ∀ x y, edist (χ x) (χ y) ≤ (L : ENNReal) * riemannianEDistOf g x y) :
    IsCompact ((Subtype.val : U → M) ⁻¹' K) ∧
      HasCompactSupport (fun x : U => χ (x : M)) ∧
      tsupport (fun x : U => χ (x : M)) ⊆ interior ((Subtype.val : U → M) ⁻¹' K) ∧
      (∀ x y : U, edist (χ (x : M)) (χ (y : M)) ≤
        (L : ENNReal) * riemannianEDistOf (g.restrictOpen U) x y) := by
  have hKO : IsCompact ((Subtype.val : U → M) ⁻¹' K) :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK
      (fun x hx => ⟨⟨x, hKU hx⟩, rfl⟩)
  have hs : tsupport (fun x : U => χ (x : M)) ⊆
      interior ((Subtype.val : U → M) ⁻¹' K) := by
    apply ((tsupport_comp_subset_preimage χ continuous_subtype_val).trans
      (preimage_mono hχK)).trans
    exact (isOpen_interior.preimage continuous_subtype_val).subset_interior_iff.mpr
      (preimage_mono interior_subset)
  refine ⟨hKO, hKO.of_isClosed_subset (isClosed_tsupport _) (hs.trans interior_subset), hs, ?_⟩
  intro x y
  apply (hχ (x : M) (y : M)).trans
  exact mul_le_mul le_rfl (riemannianEDistOf_le_restrictOpen g U x y) bot_le bot_le
end DifferentialGeometry
