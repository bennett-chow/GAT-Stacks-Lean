/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.IntrinsicResidualOperator

/-!
# Uniform original intrinsic norms for the actual residual

The genuine differential residual operator has its full order-N gap factor
with exactly Cm input and output in the original fixed background norm.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open RicciFlow.Geometry.Operator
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

/-- The actual original residual obeys the uniform intrinsic Cm estimate
with its exact gap power, including N=0 and m=0. No diagonal regularity of
the pointwise residual is assumed. -/
theorem intrinsicResidualOperator_uniform_bound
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
    (N m : ℕ) {C : Set (ℝ × ℝ)} (hC : IsCompact C) (hCO : C ⊆ O ×ˢ O) :
    ∃ A > 0, ∀ f : M → ℝ, ∀ hf : ContMDiff I 𝓘(ℝ, ℝ) m f,
      ∀ p ∈ C, p.1 < p.2 →
      ∃ hE : ContMDiff I 𝓘(ℝ, ℝ) m
        (intrinsicResidualOperator g Q d.coefficients d.domain d.radius N p.1 p.2 f),
        finiteCovariantNorm q₀ m _ hE ≤ A * (p.2 - p.1) ^ N * finiteCovariantNorm q₀ m f hf := by
  let J := I.transContinuousLinearEquiv e
  let G := fun r => modelChangeMetric e (g r)
  let Φ : M ≃ₘ⟮I, J⟯ M := e.toTransContinuousLinearEquiv I M
  have hΦ (x : M) : Φ x = x := rfl
  have hQJ := (contMDiffOn_iff_of_identity_diffeomorph (timeModelDiffeomorph Φ)
    (identity_diffeomorph_time_product Φ hΦ) le_rfl).mp hQ
  obtain ⟨_, B, _, hB, h⟩ := d.global_bounds b G hO₀
    (modelChangeMetric_contMDiffOn e g O₀ hg) Q hQJ hO hOO₀ N m hC hCO
  obtain ⟨D, hD, hd⟩ := exists_intrinsicNorm_modelObservation_equivalence q₀ e d.cores d.cover m
  refine ⟨D * B * D, mul_pos (mul_pos hD (zero_lt_one.trans_le hB)) hD, ?_⟩
  intro f hf p hp hst
  have hfJ := scalarContMDiff_modelChange e m hf
  obtain ⟨_, _, hEJ, _, hn⟩ := h f hfJ p hp hst
  have hEI := (contMDiff_iff_of_identity_diffeomorph Φ hΦ (by simp)).mpr hEJ
  have he := normalResidualOperator_modelChange e b g Q hO d N (hCO hp).2 hst f
  have hE := he ▸ hEI
  refine ⟨hE, ?_⟩
  calc
    _ = finiteCovariantNorm q₀ m _ hEI := (finiteCovariantNorm_congr q₀ m hEI hE he).symm
    _ ≤ D * ‖finiteChartJetObservation d.cores m _ hEJ‖ := (hd _ hEI hEJ).1
    _ ≤ D * (B * ‖finiteChartJetObservation d.cores m f hfJ‖ * (p.2 - p.1) ^ N) :=
      mul_le_mul_of_nonneg_left hn hD.le
    _ ≤ D * (B * (D * finiteCovariantNorm q₀ m f hf) * (p.2 - p.1) ^ N) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hd f hf hfJ).2 (zero_le_one.trans hB))
          (pow_nonneg (sub_nonneg.mpr hst.le) _)) hD.le
    _ = _ := by ring

end HeatParametrix
