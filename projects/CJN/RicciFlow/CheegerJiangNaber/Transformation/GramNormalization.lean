/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Splitting.RealGram
import RicciFlow.CheegerJiangNaber.Transformation.Contract
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.GradientComparison

/-! Positive triangular normalization of actual CJN splitting coordinates.
The algebraic existence, uniqueness and quantitative bounds reuse the pinned
CN2015 library. The averaged Gram matrix uses normalized ball volume. -/

noncomputable section
open Set Filter MeasureTheory Bundle Manifold Matrix Finset
open scoped ENNReal ProbabilityTheory Manifold ContDiff Matrix.Norms.Operator

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual normalized-volume Gram matrix of the coordinate gradients. -/
def averagedGradientGram (g : SmoothRiemannianMetric I M) {k : ℕ}
    (u : Fin k → M → ℝ) (p : M) (r : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun a b => ∫ x, g.inner x (gradFun g (u a) x) (gradFun g (u b) x)
    ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p r]

/-- Fixed coordinate transformations act on the actual mean Gram matrix by
row congruence. Only local differentiability and integrability from splitting
are used. -/
theorem IsHarmonicSplittingOnBall.averagedGradientGram_transform
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {p : M} {r ε : ℝ} (h : IsHarmonicSplittingOnBall g u p r ε)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    averagedGradientGram g (transformCoordinates A u) p r =
      A * averagedGradientGram g u p r * Aᵀ := by
  let μ := riemannianVolumeMeasure I M g
  let U := riemannianBallOf g p r
  let ν := μ[|U]
  let F : M → Matrix (Fin k) (Fin k) ℝ :=
    fun x a b => g.inner x (gradFun g (u a) x) (gradFun g (u b) x)
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hdiff : ∀ᵐ x ∂ν, ∀ a, MDifferentiableAt I 𝓘(ℝ, ℝ) (u a) x :=
    ProbabilityTheory.ae_cond_of_forall_mem hU.measurableSet (fun x hx a =>
      ((h.smooth a).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
  have hint : ∀ a b, Integrable (fun x => F x a b) ν := h.integrable_gram
  have hm := Matrix.integral_congruence F hint A
  ext a b
  have hmab := congrArg (fun T : Matrix (Fin k) (Fin k) ℝ => T a b) hm
  change (∫ x, (A * F x * Aᵀ) a b ∂ν) =
    (A * averagedGradientGram g u p r * Aᵀ) a b at hmab
  rw [← hmab]
  apply integral_congr_ae
  filter_upwards [hdiff] with x hx
  exact (congrArg₂ (fun v w => g.inner x v w)
    (gradFun_matrix_rows g A u hx a) (gradFun_matrix_rows g A u hx b)).trans
      (congrArg (fun T : Matrix (Fin k) (Fin k) ℝ => T a b)
        (g.gramMatrix_matrix_rows x (fun j => gradFun g (u j) x) A))

/-- A CJN splitting with sufficiently small absolute Gram budget admits a
positive triangular exact normalization with a quantitative identity bound.
No claim about the full transformed splitting tolerance is made here. -/
theorem IsHarmonicSplittingOnBall.exists_positive_gram_normalization
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {p : M} {r ε : ℝ} (h : IsHarmonicSplittingOnBall g u p r ε)
    (hsmall : (k : ℝ) * ε ≤ 1 / 2) :
    ∃ A : Matrix (Fin k) (Fin k) ℝ, A.IsLowerTriangular ∧ (∀ a, 0 < A a a) ∧
      0 < A.det ∧ averagedGradientGram g (transformCoordinates A u) p r = 1 ∧
      ‖A - 1‖ ≤ (2 * (k : ℝ) ^ 2 *
        (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k)) * ε := by
  let μ := riemannianVolumeMeasure I M g
  let ν := μ[|riemannianBallOf g p r]
  let : IsProbabilityMeasure ν :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite h.mass_ne_zero h.mass_ne_top
  let F : M → Matrix (Fin k) (Fin k) ℝ :=
    fun x a b => g.inner x (gradFun g (u a) x) (gradFun g (u b) x)
  have hint : ∀ a b, Integrable (fun x => F x a b) ν := h.integrable_gram
  have hpsd : ∀ᵐ x ∂ν, (F x).PosSemidef :=
    Eventually.of_forall (fun x => g.gramMatrix_posSemidef x _)
  have herr : ∀ a b, (∫ x, |F x a b - if a = b then 1 else 0| ∂ν) ≤ ε :=
    fun a b => (h.real_gram_bounds a b).2.le
  obtain ⟨A, hAt, hAp, hdet, hA⟩ :=
    Matrix.exists_lower_triangular_normalization_of_mean_abs_error F hint hpsd
      (hsmall.trans_lt (by norm_num)) herr
  have hclose : ∀ a b, |averagedGradientGram g u p r a b -
      if a = b then 1 else 0| ≤ ε := by
    intro a b
    change |(∫ x, F x a b ∂ν) - if a = b then 1 else 0| ≤ ε
    have he : (∫ x, F x a b - if a = b then 1 else 0 ∂ν) =
        (∫ x, F x a b ∂ν) - if a = b then 1 else 0 := by
      rw [integral_sub (hint a b) (integrable_const _)]
      simp
    rw [← he]
    exact abs_integral_le_integral_abs.trans (herr a b)
  refine ⟨A, hAt, hAp, hdet, ?_, ?_⟩
  · rw [h.averagedGradientGram_transform]
    exact hA
  · exact Matrix.linfty_norm_sub_one_le_of_positive_lower_triangular_normalization
      hAt hAp h.tolerance_pos.le hsmall hclose hA

/-- Positive triangular exact normalizations of the same actual gradient
family on the same ball are unique. -/
theorem IsHarmonicSplittingOnBall.positive_gram_normalization_unique
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {p : M} {r ε : ℝ} (h : IsHarmonicSplittingOnBall g u p r ε)
    {A B : Matrix (Fin k) (Fin k) ℝ}
    (hAt : A.IsLowerTriangular) (hBt : B.IsLowerTriangular)
    (hAp : ∀ a, 0 < A a a) (hBp : ∀ a, 0 < B a a)
    (hA : averagedGradientGram g (transformCoordinates A u) p r = 1)
    (hB : averagedGradientGram g (transformCoordinates B u) p r = 1) : A = B := by
  rw [h.averagedGradientGram_transform] at hA hB
  exact Matrix.eq_of_lower_triangular_positive_normalizations hAt hBt hAp hBp hA hB

end CheegerJiangNaber
