/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Elliptic.Lichnerowicz
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Inequality

/-! # Integrated Bochner identity and a surface Hessian lower bound

All quantities use the actual metric and its Riemannian volume. The existing
`chartHessFrobeniusSq` is the intrinsic squared Hessian norm, as identified by
the pinned Hessian norm bridge. No orientation or eigenfunction is assumed.
-/

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The integrated scalar Bochner identity on a compact boundaryless manifold. -/
theorem integral_hessian_sq_add_ricci_gradient_eq_laplacian_sq
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    (∫ x, chartHessFrobeniusSq g f x ∂riemannianVolumeMeasure I M g) +
      (∫ x, ricciTensor g x (gradFun g f x) (gradFun g f x)
        ∂riemannianVolumeMeasure I M g) =
      ∫ x, (ΔG g ⟨f, hf⟩ x) ^ 2 ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let F : C^∞⟮I, M; ℝ⟯ := ⟨f, hf⟩
  let Hs := chartHessFrobeniusSq g f
  let Rc := fun x => ricciTensor g x (gradFun g f x) (gradFun g f x)
  let Cr := fun x => g.inner x (gradFun g f x) (gradFun g (ΔG g F) x)
  have hΔ := Δ_g_contMDiff g F
  have hH : Integrable Hs μ :=
    (chartHessFrobeniusSq_continuous g hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hR : Integrable Rc μ :=
    (ricciTensor_pairing_contMDiff g (gradG g ⟨f, hf⟩).contMDiff
      (gradG g ⟨f, hf⟩).contMDiff).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hC : Integrable Cr μ :=
    (TangentBundle.continuous_g_inner_of_smooth_sections g (gradG g F)
      (gradG g ⟨ΔG g F, hΔ⟩)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hz : (∫ x, ΔG g ⟨_, normGradSqFun_contMDiff g hf⟩ x ∂μ) = 0 :=
    integral_divergence_eq_zero_of_compact g (gradG g ⟨_, normGradSqFun_contMDiff g hf⟩)
  have hB : (∫ x, ΔG g ⟨_, normGradSqFun_contMDiff g hf⟩ x ∂μ) =
      ∫ x, (2 * Hs x + 2 * Rc x + 2 * Cr x) ∂μ := by
    apply integral_congr_ae
    exact ae_of_all _ (bochner_pointwise_concrete_metric g hf)
  have hsum : (∫ x, (2 * Hs x + 2 * Rc x + 2 * Cr x) ∂μ) =
      2 * (∫ x, Hs x ∂μ) + 2 * (∫ x, Rc x ∂μ) + 2 * (∫ x, Cr x ∂μ) := by
    have ha := integral_add ((hH.const_mul 2).add (hR.const_mul 2)) (hC.const_mul 2)
    simp only [Pi.add_apply] at ha
    rw [ha, integral_add (hH.const_mul 2) (hR.const_mul 2),
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hgreen : (∫ x, Cr x ∂μ) = -(∫ x, (ΔG g F x) ^ 2 ∂μ) := by
    have h := green_first_integral_inner_grad_eq_neg_integral_smul_laplacian
      g hΔ hf (HasCompactSupport.of_compactSpace _)
    have he : (fun x => g.inner x (gradFun g f x) (gradFun g (ΔG g F) x)) =
        fun x => g.inner x (gradFun g (ΔG g F) x) (gradFun g f x) :=
      funext (fun x => g.symm x _ _)
    change (∫ x, Cr x ∂μ) = _
    dsimp only [Cr]
    rw [he]
    change (∫ x, g.inner x ((gradG g ⟨ΔG g F, hΔ⟩) x)
      ((gradG g F) x) ∂μ) = _
    simpa only [pow_two] using h
  rw [hz, hsum, hgreen] at hB
  change (∫ x, Hs x ∂μ) + (∫ x, Rc x ∂μ) = ∫ x, (ΔG g F x) ^ 2 ∂μ
  linarith

/-- Integrated Ricci curvature in the gradient direction is controlled by
`dim-1` times the Hessian energy. This uses the trace inequality, without
requiring a pointwise Ricci sign. -/
theorem integral_ricci_gradient_le_dim_sub_one_mul_hessian
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    (∫ x, ricciTensor g x (gradFun g f x) (gradFun g f x)
      ∂riemannianVolumeMeasure I M g) ≤
      ((Module.finrank ℝ E : ℝ) - 1) *
        ∫ x, chartHessFrobeniusSq g f x ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hH := (chartHessFrobeniusSq_continuous g hf).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hL := ((Δ_g_contMDiff g ⟨f, hf⟩).continuous.pow 2).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  have htrace := integral_mono hL (hH.const_mul (Module.finrank ℝ E : ℝ))
    (laplacian_sq_le_dim_mul_hessianFrobeniusSq_of_boundaryless g hf)
  rw [integral_const_mul] at htrace
  have hb := integral_hessian_sq_add_ricci_gradient_eq_laplacian_sq g hf
  change (∫ x, chartHessFrobeniusSq g f x ∂μ) +
    (∫ x, ricciTensor g x (gradFun g f x) (gradFun g f x) ∂μ) =
    ∫ x, (ΔG g ⟨f, hf⟩ x) ^ 2 ∂μ at hb
  change (∫ x, (ΔG g ⟨f, hf⟩ x) ^ 2 ∂μ) ≤
    (Module.finrank ℝ E : ℝ) * ∫ x, chartHessFrobeniusSq g f x ∂μ at htrace
  change (∫ x, ricciTensor g x (gradFun g f x) (gradFun g f x) ∂μ) ≤
    ((Module.finrank ℝ E : ℝ) - 1) * ∫ x, chartHessFrobeniusSq g f x ∂μ
  nlinarith

omit [NeZero (Module.finrank ℝ E)] in
/-- On a surface with Ricci bounded below by `κ g`, the Hessian energy
controls `κ` times the gradient energy. Positive curvature is needed only
when using this as a coercive estimate. -/
theorem curvature_mul_integral_gradient_le_integral_hessian_of_dim_two
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 2)
    {κ : ℝ} (hRic : ∀ x : M, ∀ X : TangentSpace I x,
      κ * g.inner x X X ≤ ricciTensor g x X X)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    κ * (∫ x, normGradSqFun g f x ∂riemannianVolumeMeasure I M g) ≤
      ∫ x, chartHessFrobeniusSq g f x ∂riemannianVolumeMeasure I M g := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hG := (normGradSqFun_continuous g hf).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hR : Integrable (fun x => ricciTensor g x (gradFun g f x) (gradFun g f x)) μ :=
    (ricciTensor_pairing_contMDiff g (gradG g ⟨f, hf⟩).contMDiff
      (gradG g ⟨f, hf⟩).contMDiff).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hm := integral_mono (hG.const_mul κ) hR (fun x => by
    simpa only [normGradSqFun_def] using hRic x (gradFun g f x))
  rw [integral_const_mul] at hm
  have hh := integral_ricci_gradient_le_dim_sub_one_mul_hessian g hf
  have hh' : (∫ x, ricciTensor g x (gradFun g f x) (gradFun g f x) ∂μ) ≤
      ∫ x, chartHessFrobeniusSq g f x ∂μ := by
    simpa only [hdim, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, one_mul] using hh
  exact hm.trans hh'

end DifferentialGeometry.Geometry.Curvature
