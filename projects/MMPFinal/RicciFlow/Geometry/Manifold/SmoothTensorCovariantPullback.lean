/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothTensorCovariantSeminorms
import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.CrossTensorPullback
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.CovariantTwoTensor

/-!
# Intrinsic seminorm naturality under fixed diffeomorphisms

The actual tensor pullback preserves covariant norms when the reference metric
is pulled back along the same diffeomorphism. Compact restrictions use their
actual images; no nonemptiness assumption is made on the base or compact set.
-/

noncomputable section
open Set TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)

namespace DifferentialGeometry.CheegerGromovCompactness

/-- The existing general two-tensor norm is exactly the actual point covariant seminorm. -/
theorem tensor02CovDerivNormWith_eq_covariantPointSeminorm
    (A : Tensor0SField ∞ 2 (I := I) (M := M))
    (R : SmoothRiemannianMetric I M) (j : ℕ) (x : M) :
    tensor02CovDerivNormWith j A R R x =
      SmoothTensorTopology.covariantPointSeminorm R j x A := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis R x
  exact tensor02CovDerivNormWith_eq_iterCov A R j b
    (metricInverseInBasis_identity_of_orthonormal R b hb)

end DifferentialGeometry.CheegerGromovCompactness

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N]
  [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

local instance : CompleteSpace F := FiniteDimensional.complete ℝ F
local instance : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by decide)

namespace SmoothTensorTopology

variable [SigmaCompactSpace M]

/-- Pointwise covariant norms are unchanged by actual tensor and reference-metric pullback. -/
theorem covariantPointSeminorm_pullback (R : SmoothRiemannianMetric J N)
    (Φ : M ≃ₘ⟮I, J⟯ N) (A : Tensor0SField ∞ 2 (I := J) (M := N)) (j : ℕ) (x : M) :
    covariantPointSeminorm (Diffeomorph.pullbackMetricCross R Φ) j x
      (pullbackTensor02FieldCross Φ A) = covariantPointSeminorm R j (Φ x) A := by
  simpa only [tensor02CovDerivNormWith_eq_covariantPointSeminorm] using
    tensor02CovDerivNormWith_pullbackTensor02FieldCross R R Φ A j x

/-- A compact fixed-order norm pulls back to the norm on the actual image compact set. -/
theorem covariantOrderSeminorm_pullback (R : SmoothRiemannianMetric J N)
    (Φ : M ≃ₘ⟮I, J⟯ N) (K : Compacts M) (j : ℕ)
    (A : Tensor0SField ∞ 2 (I := J) (M := N)) :
    covariantOrderSeminorm (Diffeomorph.pullbackMetricCross R Φ) K j
      (pullbackTensor02FieldCross Φ A) =
        covariantOrderSeminorm R (K.map Φ Φ.contMDiff.continuous) j A := by
  apply le_antisymm
  · apply covariantOrderSeminorm_le _ _ _ _ (apply_nonneg _ _)
    intro x hx
    rw [covariantPointSeminorm_pullback]
    exact covariantPointSeminorm_le R (K.map Φ Φ.contMDiff.continuous) j ⟨x, hx, rfl⟩ A
  · apply covariantOrderSeminorm_le _ _ _ _ (apply_nonneg _ _)
    rintro y ⟨x, hx, rfl⟩
    rw [← covariantPointSeminorm_pullback R Φ A j x]
    exact covariantPointSeminorm_le _ K j hx _

/-- Every finite-order seminorm is natural under pullback with the pulled reference metric. -/
theorem covariantSeminorm_pullback (R : SmoothRiemannianMetric J N)
    (Φ : M ≃ₘ⟮I, J⟯ N) (K : Compacts M) (m : ℕ)
    (A : Tensor0SField ∞ 2 (I := J) (M := N)) :
    covariantSeminorm (Diffeomorph.pullbackMetricCross R Φ) K m
      (pullbackTensor02FieldCross Φ A) =
        covariantSeminorm R (K.map Φ Φ.contMDiff.continuous) m A := by
  apply le_antisymm
  · apply covariantSeminorm_le _ _ _ _ (apply_nonneg _ _)
    intro j hj x hx
    rw [covariantPointSeminorm_pullback]
    exact covariantPointSeminorm_le_covariantSeminorm R
      (K.map Φ Φ.contMDiff.continuous) hj ⟨x, hx, rfl⟩ A
  · apply covariantSeminorm_le _ _ _ _ (apply_nonneg _ _)
    rintro j hj y ⟨x, hx, rfl⟩
    rw [← covariantPointSeminorm_pullback R Φ A j x]
    exact covariantPointSeminorm_le_covariantSeminorm _ K hj hx _

omit [SigmaCompactSpace M] in
/-- On compact bases, surjectivity identifies the whole-base intrinsic seminorms exactly. -/
theorem covariantSeminorm_pullback_top [CompactSpace M] [CompactSpace N]
    (R : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N) (m : ℕ)
    (A : Tensor0SField ∞ 2 (I := J) (M := N)) :
    covariantSeminorm (Diffeomorph.pullbackMetricCross R Φ) ⊤ m
      (pullbackTensor02FieldCross Φ A) = covariantSeminorm R ⊤ m A := by
  have hK : (⊤ : Compacts M).map Φ Φ.contMDiff.continuous = ⊤ :=
    Compacts.ext (Set.image_univ_of_surjective Φ.surjective)
  rw [covariantSeminorm_pullback, hK]

end SmoothTensorTopology
