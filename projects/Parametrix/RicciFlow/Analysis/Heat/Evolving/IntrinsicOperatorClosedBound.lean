/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.IntrinsicOperatorContinuity

/-! # Uniform intrinsic finite-parametrix bounds on the closed time triangle -/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric RicciFlow.Geometry.Manifold FiniteCovariantComponents
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance (e : E ≃L[ℝ] F) : (I.transContinuousLinearEquiv e).Boundaryless :=
  boundaryless_modelChange e

/-- The actual finite-parametrix action, with its identity value on the
diagonal, has one bound in the original intrinsic Cm norm for all Cm inputs
and all ordered endpoint pairs in a compact time set. -/
theorem intrinsicExtendedOperator_uniform_bound
    (q₀ : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) {O₀ O : Set ℝ}
    (hO₀ : IsOpen O₀) (hO : IsOpen O) (hOO₀ : O ⊆ O₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (O₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (O₀ ×ˢ univ))
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q O₀ O)
    (N m : ℕ) {K : Set ℝ} (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ C ≥ 1, ∀ f : IntrinsicScalarSpace q₀ m, ∀ s ∈ K, ∀ t ∈ K, s ≤ t →
      ‖intrinsicExtendedOperator q₀ e b g Q hO d N m f (s, t)‖ ≤ C * ‖f‖ := by
  obtain ⟨A, _hA, hb⟩ := intrinsicNormalOperator_uniform_bound q₀ e b g hO₀ hO hOO₀ hg
    Q hQ d N m (hK.prod hK) (prod_mono hKO hKO)
  refine ⟨max 1 A, le_max_left _ _, fun f s hs t ht hst => ?_⟩
  rcases lt_or_eq_of_le hst with hlt | rfl
  · obtain ⟨_, hU, hn⟩ := hb f (IntrinsicScalarSpace.contMDiff q₀ m f) (s, t) ⟨hs, ht⟩ hlt
    have he : (intrinsicExtendedOperator q₀ e b g Q hO d N m f (s, t) : M → ℝ) =
        intrinsicNormalOperator g d.coefficients d.domain d.radius N s t f := by
      funext x
      exact intrinsicExtendedOperator_pos q₀ e b g Q hO d N m f (hKO ht) hlt x
    have heN := finiteCovariantNorm_congr q₀ m
      (IntrinsicScalarSpace.contMDiff q₀ m
        (intrinsicExtendedOperator q₀ e b g Q hO d N m f (s, t))) hU he
    rw [IntrinsicScalarSpace.norm_eq, heN]
    exact hn.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg f))
  · rw [intrinsicExtendedOperator_diag]
    exact le_mul_of_one_le_left (norm_nonneg f) (le_max_left _ _)

end HeatParametrix
