/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.DirichletResolventIdentities
import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletHeatSemigroup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Dirichlet heat evolution of resolvent data

The eigenbasis multipliers and the scalar fundamental theorem of calculus give
an exact vector integral identity for the actual variational resolvent and
spectral Dirichlet heat semigroup, including time zero.
-/
noncomputable section
open Manifold MeasureTheory Set
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure (modelWithCornersEuclideanHalfSpace n) M g)

/-- Heat evolution of unit-parameter Dirichlet resolvent data satisfies the integral
equation with derivative datum `R f - f`. -/
theorem dirichletHeat_resolvent_integral (f : L2) (t : ℝ) (ht : 0 ≤ t) :
    dirichletHeatSemigroup g t (weightedResolventDirichletL2 g 1 zero_lt_one f) -
      weightedResolventDirichletL2 g 1 zero_lt_one f =
      ∫ s in (0 : ℝ)..t, dirichletHeatSemigroup g s
        (weightedResolventDirichletL2 g 1 zero_lt_one f - f) := by
  let b := dirichletLaplacianHilbertBasis g
  let lam := dirichletLaplacianEigenvalue (g := g)
  let R := weightedResolventDirichletL2 g 1 zero_lt_one
  let S := dirichletHeatSemigroup g
  have hR (i : DirichletLaplacianEigenIndex g) : R (b i) = (1 + lam i)⁻¹ • b i := by
    have h := weightedResolventDirichletL2_eigenvector g 1 zero_lt_one
      (dirichletLaplacianEigenvector g i) (lam i) (dirichletLaplacianEigenvalue_nonneg i)
      (by rw [dirichletLaplacian_dirichletLaplacianEigenvector,
        H1ComplDirichletToLp_dirichletLaplacianEigenvector])
    simpa only [H1ComplDirichletToLp_dirichletLaplacianEigenvector, one_mul] using h
  have hRc (u : L2) (i : DirichletLaplacianEigenIndex g) :
      inner ℝ (b i) (R u) = (1 + lam i)⁻¹ * inner ℝ (b i) u := by
    rw [← weightedResolventDirichletL2_inner, hR, inner_smul_left]
    rfl
  have hSc (u : L2) (s : ℝ) (hs : 0 ≤ s) (i : DirichletLaplacianEigenIndex g) :
      inner ℝ (b i) (S s u) = Real.exp (-(lam i) * s) * inner ℝ (b i) u := by
    have h := abstractSpectralSemigroup_repr_apply b
      (fun i => dirichletLaplacianEigenvalue_nonneg i) hs u i
    simpa only [HilbertBasis.repr_apply_apply, heatCoeff_def, S,
      dirichletHeatSemigroup_apply, lam, b] using h
  have hint : IntervalIntegrable (fun s => S s (R f - f)) volume 0 t :=
    ContinuousOn.intervalIntegrable_of_Icc ht
      ((S.continuousOn_apply (R f - f)).mono (fun _ hs => hs.1))
  apply b.repr.injective
  ext i
  simp only [b.repr_apply_apply]
  change inner ℝ (b i) (S t (R f) - R f) =
    inner ℝ (b i) (∫ s in (0 : ℝ)..t, S s (R f - f))
  have hmove := (innerSL ℝ (b i)).intervalIntegral_comp_comm hint
  simp only [innerSL_apply_apply] at hmove
  rw [← hmove]
  rw [inner_sub_right, hSc _ _ ht, hRc]
  have hi : (∫ s in (0 : ℝ)..t, inner ℝ (b i) (S s (R f - f))) =
      ∫ s in (0 : ℝ)..t, Real.exp (-(lam i) * s) *
        (((1 + lam i)⁻¹ - 1) * inner ℝ (b i) f) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    dsimp only
    rw [hSc (R f - f) s hs.1 i, inner_sub_right, hRc]
    ring
  rw [hi]
  have hd (s : ℝ) : HasDerivAt
      (fun s => Real.exp (-(lam i) * s) * ((1 + lam i)⁻¹ * inner ℝ (b i) f))
      (Real.exp (-(lam i) * s) * (((1 + lam i)⁻¹ - 1) * inner ℝ (b i) f)) s := by
    have hder := (((hasDerivAt_id s).const_mul (-(lam i))).exp).mul_const
      ((1 + lam i)⁻¹ * inner ℝ (b i) f)
    change HasDerivAt
      (fun s => Real.exp (-(lam i) * s) * ((1 + lam i)⁻¹ * inner ℝ (b i) f))
      (Real.exp (-(lam i) * s) * (-(lam i) * 1) *
        ((1 + lam i)⁻¹ * inner ℝ (b i) f)) s at hder
    convert hder using 1
    have hc : 1 + lam i ≠ 0 := by have := dirichletLaplacianEigenvalue_nonneg i; positivity
    field_simp
    ring
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hd s) (show IntervalIntegrable
      (fun s => Real.exp (-(lam i) * s) *
        (((1 + lam i)⁻¹ - 1) * inner ℝ (b i) f)) volume 0 t from
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul_const _
        |>.intervalIntegrable 0 t)
  simpa only [mul_zero, Real.exp_zero, one_mul] using heq.symm
end DifferentialGeometry.Analysis.Parabolic.Dirichlet
