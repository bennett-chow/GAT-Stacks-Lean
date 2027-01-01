/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormedNormalParametrix
import RicciFlow.Analysis.Heat.Evolving.NormalResidualGaussian

/-! # All-order intrinsic finite-parametrix regularity and actual residual bounds -/
set_option autoImplicit false
noncomputable section
open Set Bundle Manifold Filter
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry RicciFlow.Geometry.Metric RicciFlow.Geometry.Metric.Family
open RicciFlow.Geometry.Manifold
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance (e : E ≃L[ℝ] F) : (I.transContinuousLinearEquiv e).Boundaryless :=
  boundaryless_modelChange e

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Every actual finite order is jointly smooth in both times and both points
at positive gap in the original arbitrary normed model. No regularity of a
causal extension through zero gap is required. -/
theorem intrinsicNormalParametrix_contMDiffOn_of_modelAtlas
    (e : E ≃L[ℝ] F) (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) {Q : ℝ → M → ℝ} {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q J₀ J) (N : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (I.prod I))) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × (ℝ × (M × M)) =>
        intrinsicNormalParametrix g d.coefficients d.domain d.radius N z.1 z.2)
      {z | z.1 < z.2.1 ∧ z.2.1 ∈ J} := by
  let G := fun t => modelChangeMetric e (g t)
  let Φ : M ≃ₘ⟮I, I.transContinuousLinearEquiv e⟯ M := e.toTransContinuousLinearEquiv I M
  let Ψ := timeModelDiffeomorph (timeModelDiffeomorph (squareModelDiffeomorph Φ))
  have hΨ (p : ℝ × (ℝ × (M × M))) : Ψ p = p := rfl
  have h := (contMDiffOn_normalParametrix G d.coefficients d.isOpen_domain d.base
    d.radius N d.smooth_phase (fun j _ => d.smooth_coefficients j) d.cutoff_zero).mono
    (show {z : ℝ × (ℝ × (M × M)) | z.1 < z.2.1 ∧ z.2.1 ∈ J} ⊆
      {z | z.1 < z.2.1 ∧ (z.2.1, z.2.2.1) ∈ d.base} from
        fun _ hz => ⟨hz.1, d.full_base _ hz.2 _⟩)
  have hback := (contMDiffOn_iff_of_identity_diffeomorph Ψ hΨ le_rfl).mpr h
  simpa only [G, normalParametrix_modelChange] using hback

/-- At every positive gap, the actual time derivative and actual metric
Laplacian give the same differential residual after linear model change. -/
theorem normalParametrix_heatOperator_modelChange
    (e : E ≃L[ℝ] F) (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ) {J₀ J : Set ℝ}
    (hJ : IsOpen J)
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q J₀ J) (N : ℕ)
    {s t : ℝ} (ht : t ∈ J) (hst : s < t) (x y : M) :
    coefficientHeatOperator (fun t => modelChangeMetric e (g t)) Q
      (normalParametrix (fun t => modelChangeMetric e (g t))
        d.coefficients d.domain d.radius N s) (t, y, x) =
    coefficientHeatOperator g Q
      (intrinsicNormalParametrix g d.coefficients d.domain d.radius N s) (t, y, x) := by
  let Φ : M ≃ₘ⟮I, I.transContinuousLinearEquiv e⟯ M := e.toTransContinuousLinearEquiv I M
  have hΦ (p : M) : Φ p = p := rfl
  have hs := (d.parametrix_pointwise_generator b (fun r => modelChangeMetric e (g r))
    Q N s y hJ ht hst).1
  have hsI := (contMDiff_iff_of_identity_diffeomorph Φ hΦ le_rfl).mpr hs
  simp_rw [normalParametrix_modelChange] at hsI
  unfold coefficientHeatOperator
  simp_rw [normalParametrix_modelChange]
  rw [modelChangeMetric_laplacian e (g t) ((hsI.of_le (by simp)) x)]

variable [CompactSpace M]

/-- Every finite order has the actual residual Gaussian bound in the original
normed model, with the supplied smooth potential and exact natural gap power.
The coefficient family, radius and cutoff domain are those of the same atlas. -/
theorem intrinsicNormalParametrix_residual_gaussian_bound
    (e : E ≃L[ℝ] F) (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ}
    (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q J₀ J) (N : ℕ)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) :
    ∃ A ≥ 0, ∀ s t : ℝ, a ≤ s → s < t → t ≤ z → ∀ x y : M,
      |coefficientHeatOperator g Q
        (intrinsicNormalParametrix g d.coefficients d.domain d.radius N s) (t, y, x)| ≤
        A * (t - s) ^ ((N : ℝ) - (Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-(riemannianEDistOf (g t) y x).toReal ^ 2 / (8 * (t - s))) := by
  let Φ : M ≃ₘ⟮I, I.transContinuousLinearEquiv e⟯ M := e.toTransContinuousLinearEquiv I M
  have hΦ (p : M) : Φ p = p := rfl
  have hQG : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.transContinuousLinearEquiv e)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry Q) (J₀ ×ˢ univ) :=
    (contMDiffOn_iff_of_identity_diffeomorph (timeModelDiffeomorph Φ)
      (identity_diffeomorph_time_product Φ hΦ) le_rfl).mp hQ
  obtain ⟨A, hA, hb⟩ := d.residual_spatial_gaussian_bound b
    (fun t => modelChangeMetric e (g t)) hJ₀ (modelChangeMetric_contMDiffOn e g J₀ hg)
      Q hQG N hKJ
  refine ⟨A, hA, fun s t has hst htz x y => ?_⟩
  have he := normalParametrix_heatOperator_modelChange e b g Q hJ d N
    (hKJ ⟨has.trans hst.le, htz⟩) hst x y
  simpa only [he, modelChangeMetric_edist, ← e.toLinearEquiv.finrank_eq]
    using hb s t has hst htz x y

/-- Dropping the nonnegative-distance exponential gives the original uniform
pointwise residual power for every N, including zero. -/
theorem intrinsicNormalParametrix_residual_pointwise_bound
    (e : E ≃L[ℝ] F) (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ}
    (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q J₀ J) (N : ℕ)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) :
    ∃ A ≥ 0, ∀ s t : ℝ, a ≤ s → s < t → t ≤ z → ∀ x y : M,
      |coefficientHeatOperator g Q
        (intrinsicNormalParametrix g d.coefficients d.domain d.radius N s) (t, y, x)| ≤
        A * (t - s) ^ ((N : ℝ) - (Module.finrank ℝ E : ℝ) / 2) := by
  obtain ⟨A, hA, hb⟩ := intrinsicNormalParametrix_residual_gaussian_bound e b g hJ₀ hJ hg
    Q hQ d N hKJ
  refine ⟨A, hA, fun s t has hst htz x y => ?_⟩
  have hh := sub_pos.mpr hst
  have he : Real.exp (-(riemannianEDistOf (g t) y x).toReal ^ 2 / (8 * (t - s))) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  exact (hb s t has hst htz x y).trans
    (mul_le_of_le_one_right (mul_nonneg hA (Real.rpow_nonneg hh.le _)) he)

end HeatParametrix
