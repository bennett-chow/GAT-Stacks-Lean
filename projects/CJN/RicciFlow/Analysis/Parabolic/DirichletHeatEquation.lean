/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Parabolic.DirichletSpectralSmoothing
import DifferentialGeometry.Analysis.Sobolev.DirichletHs.Domain
import DifferentialGeometry.Analysis.Spectral.Intrinsic.HeatSemigroup.TimeDerivative
/-!
# The variational heat equation for the Dirichlet spectral semigroup

Positive-time spectral smoothing places the existing heat evolution in the domain
of the variational Dirichlet Laplacian. Comparing the eigenbasis coefficients of
its strong L² time derivative identifies that derivative with this Laplacian.
Testing against a smooth function supported in the interior gives the heat
equation with the actual Riemannian volume and scalar Laplacian.

This is an L² evolution and an integral test equation on a compact manifold with
boundary. It does not construct pointwise heat-kernel values or prove positivity.
-/

noncomputable section
open Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Integral.Measure
open Laplacian.WithBoundary.Dirichlet Sobolev.Hs
variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure (modelWithCornersEuclideanHalfSpace n) M g)

/-- The positive-time Dirichlet heat operator with values in the variational
Laplacian domain, equipped with its inherited H¹ norm. -/
def dirichletHeatToDomain {t : ℝ} (ht : 0 < t) : L2 →L[ℝ] dirichletLaplacianDomain g :=
  (dirichletHsTwoToLaplacianDomain g).comp (dirichletHeatToHs g (by norm_num : (0 : ℝ) ≤ 2) ht)

/-- The variational-domain lift has exactly the original L² heat value. -/
theorem dirichletHeatToDomain_realization {t : ℝ} (ht : 0 < t) (u : L2) :
    H1ComplDirichletToLp g (dirichletHeatToDomain g ht u : H1ComplDirichlet g) =
      dirichletHeatSemigroup g t u := by
  rw [dirichletHeatToDomain, ContinuousLinearMap.comp_apply,
    coe_dirichletHsTwoToLaplacianDomain, H1ComplDirichletToLp_dirichletHsOneEquivH1Compl]
  apply (dirichletLaplacianHilbertBasis g).repr.injective
  ext i
  change dirichletL2Coeff _ i = dirichletL2Coeff _ i
  rw [DirichletHs.dirichletHsZeroEquivL2_dirichletL2Coeff,
    DirichletHs.dirichletHsInclusion_coeff, DirichletHs.dirichletHsInclusion_coeff,
    dirichletHeatToHs_coeff, dirichletL2Coeff_heatSemigroup g ht.le]

/-- The strong L² time derivative of the heat semigroup is the actual variational
Dirichlet Laplacian of its positive-time domain lift. -/
theorem dirichletHeatSemigroup_hasDerivAt {t : ℝ} (ht : 0 < t) (u : L2) :
    HasDerivAt (fun s => dirichletHeatSemigroup g s u)
      (dirichletLaplacian g (dirichletHeatToDomain g ht u)) t := by
  have hd := abstractSpectralSemigroup_hasDerivAt (dirichletLaplacianHilbertBasis g)
    (fun i => dirichletLaplacianEigenvalue_nonneg i) ht u
  have heq : abstractSpectralSemigroupDeriv (dirichletLaplacianHilbertBasis g)
      dirichletLaplacianEigenvalue t u =
      dirichletLaplacian g (dirichletHeatToDomain g ht u) := by
    apply (dirichletLaplacianHilbertBasis g).repr.injective
    ext i
    rw [abstractSpectralSemigroupDeriv_repr_apply (dirichletLaplacianHilbertBasis g)
      (fun i => dirichletLaplacianEigenvalue_nonneg i) ht]
    change _ = dirichletL2Coeff _ i
    rw [dirichletHeatToDomain, ContinuousLinearMap.comp_apply,
      dirichletLaplacian_dirichletHsTwoToLaplacianDomain,
      DirichletHs.dirichletHsZeroEquivL2_dirichletL2Coeff,
      dirichletHsLaplacian_coeff, DirichletHs.dirichletHsInclusion_coeff,
      dirichletHeatToHs_coeff]
    simp only [heatDerivCoeff_def, dirichletL2Coeff, mul_assoc]
  rw [heq] at hd
  exact hd

private theorem inner_smooth_eq_integral (v : L2) (φ : SmoothScalarDirichlet g) :
    ⟪v, smoothToLpDirichlet g φ⟫_ℝ =
      ∫ x, v x * φ.toFun x ∂riemannianVolumeMeasure (modelWithCornersEuclideanHalfSpace n) M g := by
  simp only [L2.inner_def, RCLike.inner_apply, conj_trivial]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp φ.memLp_two] with x hx
  change smoothToLpDirichlet g φ x = φ.toFun x at hx
  rw [hx, mul_comm]

/-- The Dirichlet heat semigroup satisfies the heat equation against every smooth
interior-supported test function, using Riemannian volume and the scalar Laplacian. -/
theorem dirichletHeatSemigroup_weak_heat_equation {t : ℝ} (ht : 0 < t) (u : L2)
    (φ : SmoothScalarDirichlet g) :
    HasDerivAt
      (fun s => ∫ x, dirichletHeatSemigroup g s u x * φ.toFun x
        ∂riemannianVolumeMeasure (modelWithCornersEuclideanHalfSpace n) M g)
      (∫ x, dirichletHeatSemigroup g t u x *
        Geometry.Operator.WithBoundary.ΔGWithBoundary
          (I := modelWithCornersEuclideanHalfSpace n) g φ.smooth φ.interior_support x
        ∂riemannianVolumeMeasure (modelWithCornersEuclideanHalfSpace n) M g) t := by
  have hd := (dirichletHeatSemigroup_hasDerivAt g ht u).inner ℝ
    (hasDerivAt_const t (smoothToLpDirichlet g φ))
  simp only [inner_zero_right, zero_add] at hd
  simp_rw [inner_smooth_eq_integral g] at hd
  rw [integral_dirichletLaplacian_mul_smooth, dirichletHeatToDomain_realization] at hd
  exact hd

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
