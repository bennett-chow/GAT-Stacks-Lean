/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentChartCoreBounds
import DifferentialGeometry.Geometry.Operator.Laplacian.Pullback
import DifferentialGeometry.Geometry.Operator.Pullback

/-! Actual scalar operator transport through regular-chart local isometries,
including different source and target Euclidean manifold models. -/
noncomputable section
open Bundle Filter Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy
variable {E F H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]
  {N : Type u} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]
  [BoundarylessManifold J N]

/-- Smoothness, genuine harmonicity and unit gradient pull back along an
actual injective local metric isometry. No scalar operator identity is assumed. -/
theorem smooth_harmonic_unit_comp_of_local_isometry
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (Φ : M → N) (hΦ : IsLocalDiffeomorph I J ∞ Φ) (hi : Function.Injective Φ)
    (hmetric : ∀ x (v w : TangentSpace I x), g.inner x v w =
      h.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w))
    {f : N → ℝ} (hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ f)
    (hlap : ∀ x, laplacian (LeviCivita h) h f x = 0)
    (hunit : ∀ x, normGradSqFun h f x = 1) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (f ∘ Φ) ∧
      (∀ x, laplacian (LeviCivita g) g (f ∘ Φ) x = 0) ∧
      (∀ x, normGradSqFun g (f ∘ Φ) x = 1) := by
  refine ⟨hf.comp hΦ.contMDiff,?_,?_⟩
  · intro x
    obtain ⟨Ψ,hsource,hΨ⟩ :=
      exists_univ_partialDiffeomorph_of_injective_localDiffeomorph Φ hΦ hi x
    have hx : x ∈ Ψ.source := by rw [hsource]; trivial
    have heq := laplacian_eq_of_partialDiffeomorph_inner g h Ψ hx
      (Eventually.of_forall (fun y v w => by rw [hΨ]; exact hmetric y v w))
      (hf.contMDiffAt.of_le (by decide))
    rw [hΨ,hlap] at heq
    exact heq
  · have heq : g = localPullMetric h Φ hΦ := by
      apply SmoothRiemannianMetric.ext_inner
      intro x v w
      rw [localPullMetric_inner]
      exact hmetric x v w
    intro x
    rw [heq,normGradSqFun_localPull h Φ hΦ f x
      (hf.mdifferentiable (by simp) _),hunit]

end RicciFlow.VolumeDichotomy
