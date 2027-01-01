/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.BochnerEnergy
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative
import DifferentialGeometry.Analysis.Elliptic.WeakLaplacian
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Actual regularized gradient norms and the scalar Kato inequality. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.Measure Integral.DivergenceTheorem Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Positive regularizations of the square root of a smooth nonnegative function
are actual smooth functions on the whole manifold. -/
theorem contMDiff_sqrt_pos_add (e : M → ℝ) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e)
    (he0 : ∀ x, 0 ≤ e x) {ε : ℝ} (hε : 0 < ε) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => Real.sqrt (ε + e x)) := by
  intro x
  have hp : 0 < ε + e x := add_pos_of_pos_of_nonneg hε (he0 x)
  exact (Real.contDiffAt_sqrt hp.ne').contMDiffAt.comp x
    (contMDiffAt_const.add he.contMDiffAt)

omit [I.Boundaryless] [T2Space M] in
/-- The Bochner and squared-gradient inequalities imply the genuine smooth
regularized square-root Laplacian bound, without dividing by a vanishing energy. -/
theorem laplacian_sqrt_pos_add_ge_of_energy_bounds
    (g : SmoothRiemannianMetric I M) {e : M → ℝ}
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (he0 : ∀ y, 0 ≤ e y)
    {x : M} {H κ ε : ℝ} (hH : 0 ≤ H) (hκ : 0 ≤ κ) (hε : 0 < ε)
    (hΔ : 2 * H - 2 * κ * e x ≤ laplacian (LeviCivita g) g e x)
    (hgrad : normGradSqFun g e x ≤ 4 * H * e x) :
    -κ * Real.sqrt (ε + e x) ≤
      laplacian (LeviCivita g) g (fun y => Real.sqrt (ε + e y)) x := by
  let q := fun y => Real.sqrt (ε + e y)
  have hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q := contMDiff_sqrt_pos_add e he he0 hε
  have hqp : 0 < q x := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hε (he0 x))
  have hsq (y : M) : q y * q y = ε + e y :=
    Real.mul_self_sqrt (add_nonneg hε.le (he0 y))
  have hfun : (fun y => q y * q y) = (fun y => ε + e y) := funext hsq
  have hge : gradientFun g e x = (2 * q x) • gradientFun g q x := by
    have h := gradientFun_mul_self g (hq.mdifferentiableAt (by simp) (x := x))
    rw [hfun, gradientFun_add g mdifferentiableAt_const (he.mdifferentiableAt (by simp)),
      gradientFun_const, zero_add] at h
    exact h
  have hnorm : normGradSqFun g e x = (2 * q x) ^ 2 * normGradSqFun g q x := by
    simp only [normGradSqFun_def, ← gradient_eq_gradFun, hge]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have hqnorm : normGradSqFun g q x ≤ H := by
    rw [hnorm] at hgrad
    have hsqx : q x ^ 2 = ε + e x := by simpa only [pow_two] using hsq x
    have heH := mul_nonneg hH hε.le
    nlinarith [sq_pos_of_pos hqp]
  have hprod := laplacian_mul_at (LeviCivita g) g
    (Eventually.of_forall (hq.mdifferentiable (by simp)))
    (Eventually.of_forall (hq.mdifferentiable (by simp)))
    ((gradientFun_contMDiffAt g hq.contMDiffAt).mdifferentiableAt (by simp))
    ((gradientFun_contMDiffAt g hq.contMDiffAt).mdifferentiableAt (by simp)) (x := x)
  rw [hfun, laplacian_add_const (LeviCivita g) g ε
    (Eventually.of_forall (he.mdifferentiable (by simp)))
    ((gradientFun_contMDiffAt g he.contMDiffAt).mdifferentiableAt (by simp))] at hprod
  change laplacian (LeviCivita g) g e x = q x * laplacian (LeviCivita g) g q x +
    q x * laplacian (LeviCivita g) g q x + 2 * normGradSqFun g q x at hprod
  have hneg : -κ * (q x * q x) ≤ q x * laplacian (LeviCivita g) g q x := by
    rw [hsq]
    nlinarith [mul_nonneg hκ hε.le]
  have hfinal : -κ * q x ≤ laplacian (LeviCivita g) g q x := by
    apply (mul_le_mul_iff_right₀ hqp).mp
    nlinarith only [hneg]
  exact hfinal


private theorem hessian_norm_eq (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (x : M) :
    normSq0S g x 2 (hessTensorAt g u x) = chartHessFrobeniusSq g u x := by
  have hh : hessTensorAt g u x = hessianSec (leviCivitaConnectionOfMetric g)
      (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally g) u hu x := by
    ext v
    have hv : v = vec2 (I := I) (v 0) (v 1) := by
      ext a
      fin_cases a <;> rfl
    rw [hv, hessTensorAt_apply, hessSec_inner_cov _ _ g
      (leviCivitaConnectionOfMetric_isLeviCivita g).1, hessFun_eq_cov_grad g hu]
    rfl
  rw [hh]
  exact hessSec_normSq g hu x

/-- Actual regularized gradient lengths of a harmonic function satisfy the Kato
Laplacian bound under the local Ricci lower bound. Critical points are included. -/
theorem laplacian_regularized_gradient_norm_ge_of_harmonic
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) {U : Set M} (hU : IsOpen U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε)
    (hRic : ricciBoundedBelowOn g U (-κ)) {x : M} (hx : x ∈ U) :
    -κ * Real.sqrt (ε + normGradSqFun g u x) ≤
      laplacian (LeviCivita g) g (fun y => Real.sqrt (ε + normGradSqFun g u y)) x := by
  let e := normGradSqFun g u
  let H := normSq0S g x 2 (hessTensorAt g u x)
  have he := normGradSqFun_contMDiff g hu
  have hH : 0 ≤ H := normSq0S_nonneg g x 2 (hessTensorAt g u x)
  have he0 (y : M) : 0 ≤ e y := normGradSqFun_nonneg g u y
  have hgrad := sqrt_inner_gradFun_pairing_le_of_contMDiffOn g isOpen_univ (mem_univ x)
    hu.contMDiffOn hu.contMDiffOn
  change Real.sqrt (normGradSqFun g e x) ≤
    Real.sqrt H * Real.sqrt (e x) + Real.sqrt H * Real.sqrt (e x) at hgrad
  have hgradSq : normGradSqFun g e x ≤ 4 * H * e x := by
    have hh := mul_self_le_mul_self (Real.sqrt_nonneg _) hgrad
    rw [← pow_two, Real.sq_sqrt (normGradSqFun_nonneg g e x)] at hh
    have hright : (Real.sqrt H * Real.sqrt (e x) + Real.sqrt H * Real.sqrt (e x)) *
        (Real.sqrt H * Real.sqrt (e x) + Real.sqrt H * Real.sqrt (e x)) = 4 * H * e x := by
      calc
        _ = 4 * (Real.sqrt H) ^ 2 * (Real.sqrt (e x)) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hH, Real.sq_sqrt (he0 x)]
    exact hh.trans_eq hright
  have hΔ : 2 * H - 2 * κ * e x ≤ laplacian (LeviCivita g) g e x := by
    have hzero : gradFun g (ΔG g ⟨u, hu⟩) x = 0 :=
      gradFun_eq_zero_of_eventuallyEq_zero g (by
        filter_upwards [hU.mem_nhds hx] with y hy
        rw [← laplacian_levi_eq g hu]
        exact hharm y hy)
    have hb := bochner_pointwise_concrete_metric g hu x
    rw [hzero, map_zero, mul_zero, add_zero, ← hessian_norm_eq g hu x] at hb
    have hr := hRic x hx (gradFun g u x)
    change -κ * e x ≤ _ at hr
    rw [← laplacian_levi_eq g he] at hb
    change laplacian (LeviCivita g) g e x = 2 * H + _ at hb
    linarith
  exact laplacian_sqrt_pos_add_ge_of_energy_bounds g he he0 hH hκ hε hΔ hgradSq

end DifferentialGeometry
