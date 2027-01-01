/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Transformation.FamilyGramIdentity
import RicciFlow.CheegerJiangNaber.Splitting.ToComponent
import RicciFlow.Analysis.LinearAlgebra.NormalizationInverse
import RicciFlow.Analysis.LinearAlgebra.InverseEllipsoids

/-! Inverse and ellipsoid bounds from intrinsic family normalization and ball containment. -/

noncomputable section
open Set Filter Manifold MeasureTheory Matrix
open scoped Manifold ContDiff ENNReal ProbabilityTheory Matrix.Norms.Operator
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
/-- The original differential controls the diagonal average on a contained
ball whenever its actual volume is positive and finite. -/
theorem IsHarmonicSplittingOnBall.averagedGradientGram_diag_le_of_subset_of_mass
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {p x : M} {R R₀ δ : ℝ} (h : IsHarmonicSplittingOnBall g u p R₀ δ)
    (hsub : riemannianBallOf g x R ⊆ riemannianBallOf g p R₀)
    (hm0 : riemannianVolumeMeasure I M g (riemannianBallOf g x R) ≠ 0)
    (hmfin : riemannianVolumeMeasure I M g (riemannianBallOf g x R) ≠ ⊤)
    (a : Fin k) : averagedGradientGram g u x R a a ≤ (1 + δ) ^ 2 := by
  let μ := riemannianVolumeMeasure I M g
  let L := riemannianBallOf g x R
  let ν := μ[|L]
  let : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure_of_finite hm0 hmfin
  have hLm : MeasurableSet L :=
    (isOpen_lt (continuous_riemannianEDist g x) continuous_const).measurableSet
  have hle : ∀ᵐ x ∂ν, g.inner x (gradFun g (u a) x) (gradFun g (u a) x) ≤ (1 + δ) ^ 2 := by
    apply ProbabilityTheory.ae_cond_of_forall_mem hLm
    intro x hx
    have hh := h.gradient a x (hsub hx)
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

/-- Exact normalization supplies inverse entry bounds on any contained ball;
no larger smoothness buffer or completeness assumption is needed. -/
theorem PositiveNormalizedSplittingFamily.abs_inv_apply_le_of_subset
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {p x : M} {R₀ δ ρ ε R : ℝ} (h : IsHarmonicSplittingOnBall g u p R₀ δ)
    (F : PositiveNormalizedSplittingFamily g u x ρ ε)
    (hρR : ρ ≤ R) (hR : R ≤ 1)
    (hsub : riemannianBallOf g x R ⊆ riemannianBallOf g p R₀)
    (a b : Fin k) : |(F.matrix R)⁻¹ a b| ≤ 1 + δ := by
  have hs := F.splitting R hρR hR
  exact Matrix.abs_inv_apply_le_of_normalization (by linarith [h.tolerance_pos])
    (F.det_pos hρR hR).ne' (F.normalizes_original_gram hρR hR)
    (h.averagedGradientGram_diag_le_of_subset_of_mass hsub hs.mass_ne_zero hs.mass_ne_top) a b

/-- The inverse operator norm bound holds up to non-strict containment endpoints. -/
theorem PositiveNormalizedSplittingFamily.norm_inv_le_of_subset
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {p x : M} {R₀ δ ρ ε R : ℝ} (h : IsHarmonicSplittingOnBall g u p R₀ δ)
    (F : PositiveNormalizedSplittingFamily g u x ρ ε)
    (hρR : ρ ≤ R) (hR : R ≤ 1)
    (hsub : riemannianBallOf g x R ⊆ riemannianBallOf g p R₀) :
    ‖(F.matrix R)⁻¹‖ ≤ (k : ℝ) * (1 + δ) :=
  Matrix.linfty_opNorm_le_card_mul_of_apply_le _ (by linarith [h.tolerance_pos])
    (F.abs_inv_apply_le_of_subset h hρR hR hsub)

/-- A determinant lower bound from the family itself and the original gradient
bound on the contained ball, without imposing a strict background buffer. -/
theorem PositiveNormalizedSplittingFamily.det_lower_of_subset
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {p x : M} {R₀ δ ρ ε R : ℝ} (h : IsHarmonicSplittingOnBall g u p R₀ δ)
    (F : PositiveNormalizedSplittingFamily g u x ρ ε)
    (hρR : ρ ≤ R) (hR : R ≤ 1)
    (hsub : riemannianBallOf g x R ⊆ riemannianBallOf g p R₀) :
    ((1 + δ) ^ k)⁻¹ ≤ (F.matrix R).det := by
  have hs := F.splitting R hρR hR
  exact Matrix.det_lower_of_positive_triangular_normalization
    (by linarith [h.tolerance_pos]) (F.lower R hρR hR) (F.det_pos hρR hR)
    (F.normalizes_original_gram hρR hR)
    (h.averagedGradientGram_diag_le_of_subset_of_mass hsub hs.mass_ne_zero hs.mass_ne_top)

/-- The actual inverse-ellipsoid volume upper bound on any contained ball. -/
theorem PositiveNormalizedSplittingFamily.volume_inverseEllipsoid_le_of_subset
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {p x : M} {R₀ δ ρ ε R : ℝ} (h : IsHarmonicSplittingOnBall g u p R₀ δ)
    (F : PositiveNormalizedSplittingFamily g u x ρ ε)
    (hρR : ρ ≤ R) (hR : R ≤ 1)
    (hsub : riemannianBallOf g x R ⊆ riemannianBallOf g p R₀)
    (z : EuclideanSpace ℝ (Fin k)) (σ : ℝ) :
    volume ((F.matrix R).inverseEllipsoid z σ) ≤ ENNReal.ofReal ((1 + δ) ^ k) *
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) σ) := by
  have hL : 0 < 1 + δ := by linarith [h.tolerance_pos]
  simpa only [inv_inv] using Matrix.volume_inverseEllipsoid_le_of_det_lower
    (F.matrix R) (inv_pos.mpr (pow_pos hL k)) (F.det_lower_of_subset h hρR hR hsub) z σ

/-- Radius-power form of the inverse-ellipsoid upper bound, including rank zero. -/
theorem PositiveNormalizedSplittingFamily.volume_inverseEllipsoid_le_radius_power_of_subset
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {p x : M} {R₀ δ ρ ε R σ : ℝ} (h : IsHarmonicSplittingOnBall g u p R₀ δ)
    (F : PositiveNormalizedSplittingFamily g u x ρ ε)
    (hρR : ρ ≤ R) (hR : R ≤ 1)
    (hsub : riemannianBallOf g x R ⊆ riemannianBallOf g p R₀)
    (z : EuclideanSpace ℝ (Fin k)) (hσ : 0 < σ) :
    volume ((F.matrix R).inverseEllipsoid z σ) ≤ ENNReal.ofReal ((1 + δ) ^ k * σ ^ k) *
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) := by
  have hh := F.volume_inverseEllipsoid_le_of_subset h hρR hR hsub z σ
  rw [Measure.addHaar_ball_of_pos volume 0 hσ, finrank_euclideanSpace] at hh
  have hL : 0 ≤ 1 + δ := by linarith [h.tolerance_pos]
  simpa only [Fintype.card_fin, ENNReal.ofReal_mul (pow_nonneg hL k), mul_assoc] using hh

end CheegerJiangNaber
