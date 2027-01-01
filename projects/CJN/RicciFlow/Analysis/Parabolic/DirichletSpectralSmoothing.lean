/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletHeatSemigroup
import DifferentialGeometry.Analysis.Sobolev.DirichletHs.Inclusion
import DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.Smoothing.Constants

/-!
# Positive-time spectral smoothing of the Dirichlet heat semigroup

On a compact smooth manifold with boundary, the existing Dirichlet heat semigroup
maps L² continuously into every nonnegative spectral Sobolev order. The proof uses
exponential decay of its actual eigenbasis coefficients and the pinned scalar
smoothing estimate. The L² realization identifies the lift with the original
semigroup; no alternate evolution or regularity assumption is supplied.

These are spectral regularity and operator estimates. They do not assert pointwise
smoothness, order positivity, existence of a domain kernel, or conservativity.
-/

noncomputable section
open Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal RealInnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Integral.Measure
open Laplacian.WithBoundary.Dirichlet Sobolev.Hs SpectralBounds
variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure (modelWithCornersEuclideanHalfSpace n) M g)

/-- The actual Dirichlet heat evolution multiplies each coefficient by its heat factor. -/
theorem dirichletL2Coeff_heatSemigroup {t : ℝ} (ht : 0 ≤ t) (u : L2)
    (i : DirichletLaplacianEigenIndex g) :
    dirichletL2Coeff (dirichletHeatSemigroup g t u) i =
      Real.exp (-dirichletLaplacianEigenvalue i * t) * dirichletL2Coeff u i :=
  abstractSpectralSemigroup_repr_apply (dirichletLaplacianHilbertBasis g)
    (fun i => dirichletLaplacianEigenvalue_nonneg i) ht u i

private theorem coeff_sq_sum (u : L2) :
    Summable (fun i : DirichletLaplacianEigenIndex g => (dirichletL2Coeff u i) ^ 2) := by
  simpa only [dirichletSobolevWeight_zero, one_mul,
    DirichletHs.dirichletHsZeroEquivL2_symm_coeff] using
    ((dirichletHsZeroEquivL2 g).symm u).weighted_summable

private theorem weight_coeff_bound {σ t : ℝ} (hσ : 0 ≤ σ) (ht : 0 < t)
    (u : L2) (i : DirichletLaplacianEigenIndex g) :
    dirichletSobolevWeight i σ * (dirichletL2Coeff (dirichletHeatSemigroup g t u) i) ^ 2 ≤
      (spectralSmoothingConst σ * (min t 1) ^ (-σ)) * (dirichletL2Coeff u i) ^ 2 := by
  have hl := dirichletLaplacianEigenvalue_nonneg i
  have he : Real.exp (-(2 * dirichletLaplacianEigenvalue i * t)) ≤
      Real.exp (-(2 * dirichletLaplacianEigenvalue i * min t 1)) := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_left (min_le_left t 1) (by positivity))
  have hb := (mul_le_mul_of_nonneg_left he
    (Real.rpow_nonneg (by positivity : 0 ≤ 1 + dirichletLaplacianEigenvalue i) σ)).trans
    (spectralSmoothingScalarBound hσ (lt_min ht zero_lt_one) (min_le_right t 1) hl)
  rw [dirichletL2Coeff_heatSemigroup g ht.le, mul_pow, ← mul_assoc]
  have heq : Real.exp (-dirichletLaplacianEigenvalue i * t) ^ 2 =
      Real.exp (-(2 * dirichletLaplacianEigenvalue i * t)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)

private theorem heat_weighted_summable {σ t : ℝ} (hσ : 0 ≤ σ) (ht : 0 < t)
    (u : L2) : Summable (fun i : DirichletLaplacianEigenIndex g =>
      dirichletSobolevWeight i σ * (dirichletL2Coeff (dirichletHeatSemigroup g t u) i) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (dirichletSobolevWeight_nonneg i σ)
    (sq_nonneg _)) (weight_coeff_bound g hσ ht u)
    ((coeff_sq_sum g u).mul_left _)

private def heatHsFun {σ t : ℝ} (hσ : 0 ≤ σ) (ht : 0 < t) (u : L2) :
    DirichletHs g σ :=
  ⟨fun i => dirichletL2Coeff (dirichletHeatSemigroup g t u) i,
    heat_weighted_summable g hσ ht u⟩

private theorem heatHsFun_norm_sq_le {σ t : ℝ} (hσ : 0 ≤ σ) (ht : 0 < t) (u : L2) :
    ‖heatHsFun g hσ ht u‖ ^ 2 ≤
      (spectralSmoothingConst σ * (min t 1) ^ (-σ)) * ‖u‖ ^ 2 := by
  have hu : ‖u‖ ^ 2 = ∑' i : DirichletLaplacianEigenIndex g, (dirichletL2Coeff u i) ^ 2 := by
    simpa only [LinearIsometryEquiv.norm_map, dirichletSobolevWeight_zero, one_mul,
      DirichletHs.dirichletHsZeroEquivL2_symm_coeff] using
      (DirichletHs.norm_sq_eq_tsum ((dirichletHsZeroEquivL2 g).symm u))
  rw [DirichletHs.norm_sq_eq_tsum, hu, ← tsum_mul_left]
  exact Summable.tsum_le_tsum (weight_coeff_bound g hσ ht u)
    (heat_weighted_summable g hσ ht u) ((coeff_sq_sum g u).mul_left _)

private theorem heatHsFun_norm_le {σ t : ℝ} (hσ : 0 ≤ σ) (ht : 0 < t) (u : L2) :
    ‖heatHsFun g hσ ht u‖ ≤
      Real.sqrt (spectralSmoothingConst σ * (min t 1) ^ (-σ)) * ‖u‖ := by
  have hK : 0 ≤ spectralSmoothingConst σ * (min t 1) ^ (-σ) :=
    mul_nonneg (spectralSmoothingConst_nonneg σ) (Real.rpow_nonneg (le_min ht.le zero_le_one) _)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hK]
  exact heatHsFun_norm_sq_le g hσ ht u

/-- The positive-time Dirichlet heat operator with values in a spectral Sobolev space.
Its underlying L² value is the original heat semigroup. -/
def dirichletHeatToHs {σ t : ℝ} (hσ : 0 ≤ σ) (ht : 0 < t) : L2 →L[ℝ] DirichletHs g σ :=
  LinearMap.mkContinuous
    { toFun := heatHsFun g hσ ht
      map_add' := by
        intro u v
        ext i
        simp [heatHsFun, dirichletL2Coeff, map_add]
      map_smul' := by
        intro c u
        ext i
        simp [heatHsFun, dirichletL2Coeff, map_smul] }
    (Real.sqrt (spectralSmoothingConst σ * (min t 1) ^ (-σ)))
    (heatHsFun_norm_le g hσ ht)

/-- A spectral smoothing bound, valid for every positive time and nonnegative order. -/
theorem dirichletHeatToHs_opNorm_le {σ t : ℝ} (hσ : 0 ≤ σ) (ht : 0 < t) :
    ‖dirichletHeatToHs g hσ ht‖ ≤
      Real.sqrt (spectralSmoothingConst σ * (min t 1) ^ (-σ)) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- The spectral Sobolev lift realizes the existing L² Dirichlet heat operator. -/
theorem dirichletHeatToHs_realization {σ t : ℝ} (hσ : 0 ≤ σ) (ht : 0 < t) (u : L2) :
    dirichletHsToL2 hσ (dirichletHeatToHs g hσ ht u) = dirichletHeatSemigroup g t u := by
  apply (dirichletLaplacianHilbertBasis g).repr.injective
  ext i
  exact DirichletHs.dirichletL2Coeff_dirichletHsToL2 hσ _ i

/-- Coefficients of the spectral Sobolev lift retain the actual heat evolution. -/
theorem dirichletHeatToHs_coeff {σ t : ℝ} (hσ : 0 ≤ σ) (ht : 0 < t)
    (u : L2) (i : DirichletLaplacianEigenIndex g) :
    (dirichletHeatToHs g hσ ht u).coeff i =
      Real.exp (-dirichletLaplacianEigenvalue i * t) * dirichletL2Coeff u i :=
  dirichletL2Coeff_heatSemigroup g ht.le u i

/-- Positive-time lifts agree under the canonical inclusions of Sobolev orders. -/
theorem dirichletHsInclusion_heatToHs {τ σ t : ℝ}
    (hτ : 0 ≤ τ) (hτσ : τ ≤ σ) (ht : 0 < t) (u : L2) :
    dirichletHsInclusion hτσ (dirichletHeatToHs g (hτ.trans hτσ) ht u) =
      dirichletHeatToHs g hτ ht u := by
  ext i
  rfl

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
