/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Parametrix.GaussianProduct
import DifferentialGeometry.Geometry.Operator.LaplacianLinearity

/-!
# Residual of an actual finite Gaussian sum

The actual parabolic product law, finite derivative/Laplacian linearity and
input transport equations give the exact terminal residual. This result does
not construct geometric phases or coefficients, cutoff errors or residual bounds.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Operator

namespace HeatParametrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Exact residual of the actual finite Gaussian sum under actual input transport
relations. Only the indices through `N` need spatial and time derivatives.
All time derivatives keep the geometric point fixed; `N = 0` is included. -/
theorem gaussianPhase_sum_range_residual
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : SmoothRiemannianMetric I M) (d s Q : ℝ) (N : ℕ)
    {S : ℝ → M → ℝ} {ψ : ℕ → ℝ → M → ℝ}
    {t Sdot : ℝ} {ψdot : ℕ → ℝ} {x : M} (ht : s < t)
    (hSspace : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (S t) x)
    (hψspace : ∀ j ≤ N, ContMDiffAt I 𝓘(ℝ, ℝ) 2 (ψ j t) x)
    (hStime : HasDerivAt (fun r => S r x) Sdot t)
    (hψtime : ∀ j ≤ N, HasDerivAt (fun r => ψ j r x) (ψdot j) t)
    (heik : g.inner x (gradientFun g (S t) x) (gradientFun g (S t) x) = 4 * S t x)
    (hzero : g.inner x (gradientFun g (S t) x) (gradientFun g (ψ 0 t) x) / 2 +
      (laplacian cov g (S t) x - Sdot - 2 * d) / 4 * ψ 0 t x = 0)
    (hstep : ∀ j < N,
      g.inner x (gradientFun g (S t) x) (gradientFun g (ψ (j + 1) t) x) / 2 +
        ((laplacian cov g (S t) x - Sdot - 2 * d) / 4 + ((j + 1 : ℕ) : ℝ)) *
          ψ (j + 1) t x =
      -(ψdot j - laplacian cov g (ψ j t) x + Q * ψ j t x)) :
    deriv (fun r => gaussianPhase d (r - s) (S r x) *
      ∑ j ∈ Finset.range (N + 1), (r - s) ^ j * ψ j r x) t -
      laplacian cov g (fun y => gaussianPhase d (t - s) (S t y) *
        ∑ j ∈ Finset.range (N + 1), (t - s) ^ j * ψ j t y) x +
      Q * (gaussianPhase d (t - s) (S t x) *
        ∑ j ∈ Finset.range (N + 1), (t - s) ^ j * ψ j t x) =
    gaussianPhase d (t - s) (S t x) * (t - s) ^ N *
      (ψdot N - laplacian cov g (ψ N t) x + Q * ψ N t x) := by
  let F (j : ℕ) (r : ℝ) (y : M) :=
    gaussianPhase d (r - s) (S r y) * (r - s) ^ j * ψ j r y
  let L (j : ℕ) := ψdot j - laplacian cov g (ψ j t) x + Q * ψ j t x
  let P (j : ℕ) := match j with
    | 0 => 0
    | k + 1 => (t - s) ^ k * L k
  have hD (j : ℕ) (hj : j ≤ N) :=
    hasDerivAt_gaussianPhase_mul_pow_mul d s j ht hStime (hψtime j hj)
  have hF (j : ℕ) (hj : j ≤ N) : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (F j t) x := by
    have hphase : ContMDiffAt I 𝓘(ℝ, ℝ) 2
        (fun y => -S t y / (4 * (t - s))) x := by
      convert! hSspace.neg.mul (contMDiffAt_const (c := (4 * (t - s))⁻¹)) using 1
    exact (((contMDiffAt_const.mul
      (Real.contDiff_exp.contMDiff.contMDiffAt.comp x hphase)).mul
        contMDiffAt_const).mul (hψspace j hj))
  have hterm (j : ℕ) (hj : j ≤ N) :
      deriv (fun r => F j r x) t - laplacian cov g (F j t) x + Q * F j t x =
      gaussianPhase d (t - s) (S t x) * (P (j + 1) - P j) := by
    have h := gaussianPhase_parabolic_product cov g d s Q j ht hSspace
      (hψspace j hj) hStime (hψtime j hj) heik
    change _ = gaussianPhase d (t - s) (S t x) *
      ((t - s) ^ j * L j - P j)
    rw [show (deriv (fun r => F j r x) t - laplacian cov g (F j t) x + Q * F j t x) =
      _ from h]
    cases j with
    | zero =>
        simp only [Nat.cast_zero, add_zero, pow_zero, mul_one, P]
        rw [hzero]
        simp [L]
    | succ j =>
        rw [hstep j (by omega)]
        change _ = gaussianPhase d (t - s) (S t x) *
          ((t - s) ^ (j + 1) * L (j + 1) - (t - s) ^ j * L j)
        dsimp only [L]
        rw [pow_succ]
        have hh : t - s ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht)
        field_simp
        ring
  have hsum (r : ℝ) : (fun y => gaussianPhase d (r - s) (S r y) *
      ∑ j ∈ Finset.range (N + 1), (r - s) ^ j * ψ j r y) =
      fun y => ∑ j ∈ Finset.range (N + 1), F j r y := by
    funext y
    simp only [Finset.mul_sum, F, mul_assoc]
  have htime : (fun r => gaussianPhase d (r - s) (S r x) *
      ∑ j ∈ Finset.range (N + 1), (r - s) ^ j * ψ j r x) =
      fun r => ∑ j ∈ Finset.range (N + 1), F j r x := by
    funext r
    exact congrFun (hsum r) x
  have hderiv : deriv (fun r => ∑ j ∈ Finset.range (N + 1), F j r x) t =
      ∑ j ∈ Finset.range (N + 1), deriv (fun r => F j r x) t := by
    have hdiff (j : ℕ) (hj : j ≤ N) :
        DifferentiableAt ℝ (fun r => F j r x) t := (hD j hj).differentiableAt
    have hd := HasDerivAt.sum (u := Finset.range (N + 1))
      (fun j hj => (hdiff j (by simpa using hj)).hasDerivAt)
    have hfun : (∑ j ∈ Finset.range (N + 1), fun r => F j r x) =
        fun r => ∑ j ∈ Finset.range (N + 1), F j r x := by
      funext r
      simp only [Finset.sum_apply]
    rw [hfun] at hd
    exact hd.deriv
  rw [htime, hderiv, hsum t, laplacian_finset_sum_at cov g _
    (fun j hj => ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp
      (hF j (by simpa using hj))).mono fun y hy => hy.mdifferentiableAt (by norm_num))
    (fun j hj => (gradientFun_contMDiffAt_one g (hF j (by simpa using hj))).mdifferentiableAt
      one_ne_zero)]
  rw [show gaussianPhase d (t - s) (S t x) *
    ∑ j ∈ Finset.range (N + 1), (t - s) ^ j * ψ j t x =
      ∑ j ∈ Finset.range (N + 1), F j t x from congrFun (hsum t) x]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  trans ∑ j ∈ Finset.range (N + 1),
      gaussianPhase d (t - s) (S t x) * (P (j + 1) - P j)
  · exact Finset.sum_congr rfl fun j hj => hterm j (by simpa using hj)
  rw [← Finset.mul_sum, Finset.sum_range_sub]
  simp only [P, sub_zero, L]
  ring

end HeatParametrix
