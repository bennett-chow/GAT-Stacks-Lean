/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Transformation.CoordinateAction
import RicciFlow.CheegerJiangNaber.Transformation.GramNormalization

/-! Smoothness and Gram integrability recovered from an invertible transformed splitting. -/

noncomputable section
open Set Filter Manifold MeasureTheory Matrix Finset
open scoped Manifold ContDiff ProbabilityTheory ENNReal Matrix.Norms.Operator
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Constant matrix coordinate combinations preserve local smoothness. -/
theorem contMDiffOn_transformCoordinates {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    {u : Fin k → M → ℝ} {U : Set M}
    (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U) (a : Fin k) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (transformCoordinates A u a) U :=
  contMDiffOn_finsetSum (fun b _ => contMDiffOn_const.mul (hu b))

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- All Gram entries of an arbitrary constant coordinate transformation are
integrable on the same normalized ball as the original splitting. -/
theorem IsHarmonicSplittingOnBall.integrable_gram_transform
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {p : M} {r ε : ℝ} (h : IsHarmonicSplittingOnBall g u p r ε)
    (A : Matrix (Fin k) (Fin k) ℝ) (a b : Fin k) :
    Integrable (fun x => g.inner x
      (gradFun g (transformCoordinates A u a) x)
      (gradFun g (transformCoordinates A u b) x))
      (riemannianVolumeMeasure I M g)[|riemannianBallOf g p r] := by
  let μ := riemannianVolumeMeasure I M g
  let U := riemannianBallOf g p r
  let ν := μ[|U]
  let F : M → Matrix (Fin k) (Fin k) ℝ :=
    fun x i j => g.inner x (gradFun g (u i) x) (gradFun g (u j) x)
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hd : ∀ᵐ x ∂ν, ∀ i, MDifferentiableAt I 𝓘(ℝ, ℝ) (u i) x :=
    ProbabilityTheory.ae_cond_of_forall_mem hU.measurableSet (fun x hx i =>
      ((h.smooth i).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
  have hi : Integrable (fun x => (A * F x * Aᵀ) a b) ν := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_mul]
    exact integrable_finsetSum _ (fun j _ => integrable_finsetSum _ (fun i _ =>
      ((h.integrable_gram i j).const_mul (A a i)).mul_const (A b j)))
  apply hi.congr
  filter_upwards [hd] with x hx
  exact ((congrArg₂ (fun v w => g.inner x v w)
    (gradFun_matrix_rows g A u hx a) (gradFun_matrix_rows g A u hx b)).trans
      (congrArg (fun T : Matrix (Fin k) (Fin k) ℝ => T a b)
        (g.gramMatrix_matrix_rows x (fun i => gradFun g (u i) x) A))).symm

omit [I.Boundaryless] in
/-- An invertible transformed splitting supplies smoothness of the original
coordinates on its own ball; no larger original-map domain is required. -/
theorem IsHarmonicSplittingOnBall.original_smooth_of_invertible_transform
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {p : M} {r ε : ℝ} {B : Matrix (Fin k) (Fin k) ℝ}
    (h : IsHarmonicSplittingOnBall g (transformCoordinates B u) p r ε)
    (hB : B.det ≠ 0) (a : Fin k) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) (riemannianBallOf g p r) := by
  have hh := contMDiffOn_transformCoordinates B⁻¹ h.smooth a
  rw [← transformCoordinates_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB),
    transformCoordinates_one] at hh
  exact hh

/-- An invertible transformed splitting supplies Gram integrability for the
original coordinates on the same normalized ball, including boundary scales. -/
theorem IsHarmonicSplittingOnBall.original_integrable_gram_of_invertible_transform
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {p : M} {r ε : ℝ} {B : Matrix (Fin k) (Fin k) ℝ}
    (h : IsHarmonicSplittingOnBall g (transformCoordinates B u) p r ε)
    (hB : B.det ≠ 0) (a b : Fin k) :
    Integrable (fun x => g.inner x (gradFun g (u a) x) (gradFun g (u b) x))
      (riemannianVolumeMeasure I M g)[|riemannianBallOf g p r] := by
  have hh := h.integrable_gram_transform B⁻¹ a b
  rw [← transformCoordinates_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB),
    transformCoordinates_one] at hh
  exact hh

end CheegerJiangNaber
