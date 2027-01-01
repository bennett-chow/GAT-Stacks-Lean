/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.LinearAlgebra.NormalizationInverse
import RicciFlow.CheegerJiangNaber.Transformation.FamilyComparison
import RicciFlow.CheegerJiangNaber.Splitting.ToComponent

/-! Scale-uniform inverse and determinant bounds for actual normalized splitting families. -/

noncomputable section
open Set Filter Manifold MeasureTheory Matrix
open scoped Manifold ContDiff ProbabilityTheory ENNReal Matrix.Norms.Operator
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original joint differential bound controls every diagonal Gram average
on any positive concentric subball, independently of its radius. -/
theorem IsHarmonicSplittingOnBall.averagedGradientGram_diag_le
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {k : ℕ} {u : Fin k → M → ℝ} {p : M} {R R₀ δ : ℝ}
    (h : IsHarmonicSplittingOnBall g u p R₀ δ) (hR : 0 < R) (hRR₀ : R ≤ R₀)
    (a : Fin k) : averagedGradientGram g u p R a a ≤ (1 + δ) ^ 2 := by
  let μ := riemannianVolumeMeasure I M g
  let L := riemannianBallOf g p R
  let ν := μ[|L]
  obtain ⟨hm0, hmfin⟩ := riemannianBall_volume_ne_zero_ne_top g hg p hR
  let : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure_of_finite hm0 hmfin
  have hLm : MeasurableSet L :=
    (isOpen_lt (continuous_riemannianEDist g p) continuous_const).measurableSet
  have hle : ∀ᵐ x ∂ν, g.inner x (gradFun g (u a) x) (gradFun g (u a) x) ≤ (1 + δ) ^ 2 := by
    apply ProbabilityTheory.ae_cond_of_forall_mem hLm
    intro x hx
    have hh := h.gradient a x (riemannianBallOf_mono g p hRR₀ hx)
    have h0 := metric_inner_self_nonneg g x (gradFun g (u a) x)
    have hs := Real.sq_sqrt h0
    nlinarith [Real.sqrt_nonneg (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)),
      h.tolerance_pos]
  have hi := integral_mono_of_nonneg
    (Eventually.of_forall (fun x => metric_inner_self_nonneg g x (gradFun g (u a) x)))
    (integrable_const ((1 + δ) ^ 2) : Integrable (fun _ : M => (1 + δ) ^ 2) ν) hle
  change (∫ x, g.inner x (gradFun g (u a) x) (gradFun g (u a) x) ∂ν) ≤ (1 + δ) ^ 2
  have hc : (∫ _x : M, (1 + δ) ^ 2 ∂ν) = (1 + δ) ^ 2 := by simp
  exact hi.trans_eq hc

/-- Exact normalization and the original differential bound control each
inverse entry uniformly over all valid scales. -/
theorem PositiveNormalizedSplittingFamily.abs_inv_apply_le
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {k : ℕ} {u : Fin k → M → ℝ} {p : M} {δ r ε R : ℝ}
    (h : IsHarmonicSplittingOnBall g u p 2 δ)
    (F : PositiveNormalizedSplittingFamily g u p r ε)
    (hrR : r ≤ R) (hR : R ≤ 1) (a b : Fin k) : |(F.matrix R)⁻¹ a b| ≤ 1 + δ := by
  have hn := F.normalized R hrR hR
  rw [h.averagedGradientGram_transform_of_buffer hg (by linarith : R < 2)] at hn
  exact Matrix.abs_inv_apply_le_of_normalization (by linarith [h.tolerance_pos])
    (F.det_pos hrR hR).ne' hn
    (h.averagedGradientGram_diag_le hg (F.radius_pos.trans_le hrR) (by linarith)) a b

/-- The actual inverse infinity operator bound is uniform in the valid radius. -/
theorem PositiveNormalizedSplittingFamily.norm_inv_le
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {k : ℕ} {u : Fin k → M → ℝ} {p : M} {δ r ε R : ℝ}
    (h : IsHarmonicSplittingOnBall g u p 2 δ)
    (F : PositiveNormalizedSplittingFamily g u p r ε)
    (hrR : r ≤ R) (hR : R ≤ 1) : ‖(F.matrix R)⁻¹‖ ≤ (k : ℝ) * (1 + δ) :=
  Matrix.linfty_opNorm_le_card_mul_of_apply_le _ (by linarith [h.tolerance_pos])
    (F.abs_inv_apply_le hg h hrR hR)

/-- The positive triangular determinant cannot collapse when the original
coordinate differential is bounded. This is the input to ellipsoid volume. -/
theorem PositiveNormalizedSplittingFamily.det_lower
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {k : ℕ} {u : Fin k → M → ℝ} {p : M} {δ r ε R : ℝ}
    (h : IsHarmonicSplittingOnBall g u p 2 δ)
    (F : PositiveNormalizedSplittingFamily g u p r ε)
    (hrR : r ≤ R) (hR : R ≤ 1) : ((1 + δ) ^ k)⁻¹ ≤ (F.matrix R).det := by
  have hn := F.normalized R hrR hR
  rw [h.averagedGradientGram_transform_of_buffer hg (by linarith : R < 2)] at hn
  exact Matrix.det_lower_of_positive_triangular_normalization
    (by linarith [h.tolerance_pos]) (F.lower R hrR hR) (F.det_pos hrR hR) hn
    (h.averagedGradientGram_diag_le hg (F.radius_pos.trans_le hrR) (by linarith))

end CheegerJiangNaber
