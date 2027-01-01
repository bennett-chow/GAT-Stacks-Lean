/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.DirichletWeightedEnergy
import RicciFlow.Analysis.Parabolic.DirichletHeatEquation

/-!
# Weighted L2 bounds for the actual Dirichlet heat semigroup

The completed form inequality bounds the derivative of the weighted squared
L2 norm. An integrating factor and actual C0 continuity at zero give
norm(phi S_t u) <= exp(C t) norm(phi u) whenever |grad phi|^2 <= C phi^2.
-/
noncomputable section
open Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
variable (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I_hs M g)

private theorem smoothMulLp_inner (φ : C^∞⟮I_hs, M; ℝ⟯) (u v : L2) :
    ⟪smoothMulLp g φ u, v⟫_ℝ = ⟪u, smoothMulLp g φ v⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [smoothMulLp_apply_coeFn g φ u, smoothMulLp_apply_coeFn g φ v]
    with x hu hv
  simp only [hu, hv, RCLike.inner_apply, conj_trivial]
  ring

theorem dirichlet_weighted_heat_derivative_le (φ : C^∞⟮I_hs, M; ℝ⟯)
    (u : L2) {C t : ℝ} (ht : 0 < t)
    (hφ : ∀ x, g.inner x (gradientFun g φ x) (gradientFun g φ x) ≤ C * φ x ^ 2) :
    deriv (fun s => ‖smoothMulLp g φ (dirichletHeatSemigroup g s u)‖ ^ 2) t ≤
      2 * C * ‖smoothMulLp g φ (dirichletHeatSemigroup g t u)‖ ^ 2 := by
  have hd := ((smoothMulLp g φ).hasFDerivAt.comp_hasDerivAt t
    (dirichletHeatSemigroup_hasDerivAt g ht u)).norm_sq
  simp only [Function.comp_apply] at hd
  rw [hd.deriv]
  have hb := dirichlet_weighted_energy_lower g φ
    (dirichletHeatToDomain g ht u : H1ComplDirichlet g) hφ
  have hid := dirichletLaplacian_inner_h1ComplDirichlet g
    (dirichletHeatToDomain g ht u)
    (smoothMulH1ComplDirichlet g (φ * φ) (dirichletHeatToDomain g ht u))
  rw [dirichletHeatToDomain_realization] at hb
  have hi : ⟪smoothMulLp g φ (dirichletHeatSemigroup g t u),
      smoothMulLp g φ (dirichletLaplacian g (dirichletHeatToDomain g ht u))⟫_ℝ =
      ⟪dirichletLaplacian g (dirichletHeatToDomain g ht u),
        H1ComplDirichletToLp g
          (smoothMulH1ComplDirichlet g (φ * φ) (dirichletHeatToDomain g ht u))⟫_ℝ := by
    rw [real_inner_comm, smoothMulLp_inner, H1ComplDirichletToLp_smoothMulH1ComplDirichlet,
      dirichletHeatToDomain_realization, ← smoothMulLp_mul, ContinuousLinearMap.comp_apply]
  rw [hi, hid]
  rw [dirichletHeatToDomain_realization]
  nlinarith

theorem dirichlet_weighted_heat_norm_le (φ : C^∞⟮I_hs, M; ℝ⟯)
    (u : L2) {C t : ℝ} (ht : 0 ≤ t)
    (hφ : ∀ x, g.inner x (gradientFun g φ x) (gradientFun g φ x) ≤ C * φ x ^ 2) :
    ‖smoothMulLp g φ (dirichletHeatSemigroup g t u)‖ ≤
      Real.exp (C * t) * ‖smoothMulLp g φ u‖ := by
  let f : ℝ → ℝ := fun s => ‖smoothMulLp g φ (dirichletHeatSemigroup g s u)‖ ^ 2
  have hf : ContinuousOn f (Ici 0) :=
    ((smoothMulLp g φ).continuous.comp_continuousOn
      ((dirichletHeatSemigroup g).continuousOn_apply u)).norm.pow 2
  have hd (s : ℝ) (hs : 0 < s) : DifferentiableAt ℝ f s :=
    (((smoothMulLp g φ).hasFDerivAt.comp_hasDerivAt s
      (dirichletHeatSemigroup_hasDerivAt g hs u)).norm_sq).differentiableAt
  let F : ℝ → ℝ := fun s => Real.exp (-(2 * C) * s) * f s
  have hF : ContinuousOn F (Ici 0) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hf
  have hFd (s : ℝ) (hs : 0 < s) : HasDerivAt F
      (Real.exp (-(2 * C) * s) * (deriv f s - 2 * C * f s)) s := by
    have H := (((hasDerivAt_id s).const_mul (-(2 * C))).exp).mul (hd s hs).hasDerivAt
    change HasDerivAt F (Real.exp (-(2 * C) * s) * (-(2 * C) * 1) * f s +
      Real.exp (-(2 * C) * s) * deriv f s) s at H
    convert H using 1
    ring
  have hanti : AntitoneOn F (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hF
    · intro s hs
      have hs' : 0 < s := by simpa only [interior_Ici, mem_Ioi] using hs
      exact (hFd s hs').differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : 0 < s := by simpa only [interior_Ici, mem_Ioi] using hs
      rw [(hFd s hs').deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      exact sub_nonpos.mpr (dirichlet_weighted_heat_derivative_le g φ u hs' hφ)
  have hb := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  have hf0 : f 0 = ‖smoothMulLp g φ u‖ ^ 2 := by
    dsimp only [f]
    rw [(dirichletHeatSemigroup g).apply_zero]
    rfl
  change Real.exp (-(2 * C) * t) * f t ≤ Real.exp (-(2 * C) * 0) * f 0 at hb
  rw [mul_zero, Real.exp_zero, one_mul, hf0] at hb
  have hb' := mul_le_mul_of_nonneg_left hb (Real.exp_pos (2 * C * t)).le
  have he : Real.exp (2 * C * t) * Real.exp (-(2 * C) * t) = 1 := by
    rw [← Real.exp_add]
    rw [show 2 * C * t + -(2 * C) * t = 0 by ring, Real.exp_zero]
  rw [← mul_assoc, he, one_mul] at hb'
  have he2 : Real.exp (2 * C * t) = Real.exp (C * t) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [he2] at hb'
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).mp
  rw [mul_pow]
  exact hb'
end DifferentialGeometry.Analysis.Parabolic.Dirichlet
