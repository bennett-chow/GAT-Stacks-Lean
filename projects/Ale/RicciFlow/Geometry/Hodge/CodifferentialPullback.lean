/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.Isometry
import RicciFlow.Geometry.Hodge.DiffeomorphPullback

/-! # Actual codifferential naturality under smooth metric isometries

The actual geometric codifferential is characterized by the proved integrated
adjoint identity. Genuine pullback is a bijective isometry on smooth forms and
commutes with ordinary exterior differentiation. No orientation or global
parallel frame is needed.
-/

noncomputable section
open scoped Manifold ContDiff
namespace DifferentialGeometry.DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The actual geometric codifferential commutes with genuine smooth metric
isometric pullback on a compact manifold without boundary. -/
theorem codifferential_pullback_of_isometry
    (g : SmoothRiemannianMetric I M) (Φ : M ≃ₘ⟮I, I⟯ M)
    (hmetric : ∀ x v w,
      g.inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) = g.inner x v w)
    {k : ℕ} (α : DifferentialForm I M (k + 1)) :
    codifferential g (pullback Φ Φ.contMDiff α) =
      pullback Φ Φ.contMDiff (codifferential g α) := by
  have hpair (γ : DifferentialForm I M k) :
      l2Pairing g k (codifferential g (pullback Φ Φ.contMDiff α)) (pullback Φ Φ.contMDiff γ) =
        l2Pairing g k (pullback Φ Φ.contMDiff (codifferential g α))
          (pullback Φ Φ.contMDiff γ) := by
    calc
      _ = l2Pairing g k (pullback Φ Φ.contMDiff γ)
          (codifferential g (pullback Φ Φ.contMDiff α)) := l2Pairing_symm ..
      _ = l2Pairing g (k + 1) (exteriorDerivative (pullback Φ Φ.contMDiff γ))
          (pullback Φ Φ.contMDiff α) :=
        (l2Pairing_adjoint_pair g k (pullback Φ Φ.contMDiff γ) (pullback Φ Φ.contMDiff α)).symm
      _ = l2Pairing g (k + 1) (pullback Φ Φ.contMDiff (exteriorDerivative γ))
          (pullback Φ Φ.contMDiff α) := by rw [exteriorDerivative_pullback]
      _ = l2Pairing g (k + 1) (exteriorDerivative γ) α :=
        l2Pairing_pullback_of_isometry g Φ hmetric _ _
      _ = l2Pairing g k γ (codifferential g α) := l2Pairing_adjoint_pair g k γ α
      _ = l2Pairing g k (codifferential g α) γ := l2Pairing_symm ..
      _ = _ := (l2Pairing_pullback_of_isometry g Φ hmetric _ _).symm
  apply sub_eq_zero.mp
  apply (l2Pairing_nondegenerate g k).1
  intro β
  obtain ⟨γ, rfl⟩ := (pullbackLinearEquiv Φ k).surjective β
  change l2Pairing g k
    (codifferential g (pullback Φ Φ.contMDiff α) -
      pullback Φ Φ.contMDiff (codifferential g α)) (pullback Φ Φ.contMDiff γ) = 0
  rw [map_sub, LinearMap.sub_apply, hpair, sub_self]

end DifferentialGeometry.DifferentialForm
