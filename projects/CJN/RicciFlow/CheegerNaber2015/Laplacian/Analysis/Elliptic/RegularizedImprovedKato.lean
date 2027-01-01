/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.ImprovedGradientKato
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

omit [I.Boundaryless] [T2Space M] in
/-- The Bochner and squared-gradient inequalities imply the genuine smooth
regularized square-root Laplacian bound, without dividing by a vanishing energy. -/
theorem laplacian_sqrt_pos_add_ge_hessian_of_energy_bounds
    (g : SmoothRiemannianMetric I M) {e : M → ℝ}
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (he0 : ∀ y, 0 ≤ e y)
    {x : M} {H κ ε n : ℝ} (hn1 : 1 ≤ n) (hH : 0 ≤ H) (hκ : 0 ≤ κ) (hε : 0 < ε)
    (hΔ : 2 * H - 2 * κ * e x ≤ laplacian (LeviCivita g) g e x)
    (hgrad : n * normGradSqFun g e x ≤ 4 * (n - 1) * H * e x) :
    H / (n * Real.sqrt (ε + e x)) - κ * Real.sqrt (ε + e x) ≤
      laplacian (LeviCivita g) g (fun y => Real.sqrt (ε + e y)) x := by
  have hn : 0 < n := lt_of_lt_of_le (by norm_num) hn1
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
  have hqnorm : n * normGradSqFun g q x ≤ (n - 1) * H := by
    rw [hnorm] at hgrad
    have hsqx : q x ^ 2 = ε + e x := by simpa only [pow_two] using hsq x
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hqp)).mp
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hn1) hH) hε.le]
  have hgap : H / n ≤ H - normGradSqFun g q x :=
    (div_le_iff₀ hn).mpr (by nlinarith only [hqnorm])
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
  have hneg : H / n - κ * (q x * q x) ≤ q x * laplacian (LeviCivita g) g q x := by
    rw [hsq]
    nlinarith [mul_nonneg hκ hε.le]
  change H / (n * q x) - κ * q x ≤ laplacian (LeviCivita g) g q x
  calc
    _ = (H / n - κ * (q x * q x)) / q x := by field_simp
    _ ≤ _ := (div_le_iff₀ hqp).mpr (by simpa only [mul_comm] using hneg)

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

/-- The improved lower bound retains the actual weighted Hessian term at
all critical points through positive regularization. -/
theorem laplacian_regularized_gradient_norm_ge_hessian_of_harmonic
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) {U : Set M} (hU : IsOpen U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε)
    (hRic : ricciBoundedBelowOn g U (-κ)) {x : M} (hx : x ∈ U) :
    normSq0S g x 2 (hessTensorAt g u x) /
        ((Module.finrank ℝ E : ℝ) * Real.sqrt (ε + normGradSqFun g u x)) -
      κ * Real.sqrt (ε + normGradSqFun g u x) ≤
        laplacian (LeviCivita g) g (fun y => Real.sqrt (ε + normGradSqFun g u y)) x := by
  let e := normGradSqFun g u
  let H := normSq0S g x 2 (hessTensorAt g u x)
  have he := normGradSqFun_contMDiff g hu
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
  apply laplacian_sqrt_pos_add_ge_hessian_of_energy_bounds g he
    (normGradSqFun_nonneg g u) ?_ (normSq0S_nonneg g x 2 _) hκ hε hΔ
    (finrank_mul_normGradSq_gradient_energy_le_of_laplacian_eq_zero g hu (hharm x hx))
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Module.finrank ℝ E))

/-- Improved Kato for the actual harmonic-gradient length on its positive locus. -/
theorem finrank_mul_normGradSq_regularized_gradient_norm_le_of_laplacian_eq_zero
    (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) {x : M}
    (hΔ : laplacian (LeviCivita g) g u x = 0) {ε : ℝ} (hε : 0 < ε) :
    (Module.finrank ℝ E : ℝ) *
      normGradSqFun g (fun y => Real.sqrt (ε + normGradSqFun g u y)) x ≤
        ((Module.finrank ℝ E : ℝ) - 1) * normSq0S g x 2 (hessTensorAt g u x) := by
  let e := normGradSqFun g u
  let q := fun y => Real.sqrt (ε + e y)
  have he := normGradSqFun_contMDiff g hu
  have hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q :=
    contMDiff_sqrt_pos_add e he (normGradSqFun_nonneg g u) hε
  have hfun : (fun y => q y * q y) = fun y => ε + e y :=
    funext fun y => Real.mul_self_sqrt (add_nonneg hε.le (normGradSqFun_nonneg g u y))
  have hge : gradientFun g e x = (2 * q x) • gradientFun g q x := by
    have h := gradientFun_mul_self g (hq.mdifferentiableAt (by simp) (x := x))
    rw [hfun, gradientFun_add g mdifferentiableAt_const (he.mdifferentiableAt (by simp)),
      gradientFun_const, zero_add] at h
    exact h
  have hnorm : normGradSqFun g e x = 4 * (ε + e x) * normGradSqFun g q x := by
    simp only [normGradSqFun_def, ← gradient_eq_gradFun, hge]
    simp only [map_smul, smul_apply, smul_eq_mul]
    have hsq : q x ^ 2 = ε + e x :=
      Real.sq_sqrt (add_nonneg hε.le (normGradSqFun_nonneg g u x))
    calc
      _ = 4 * (q x) ^ 2 * g.inner x (gradientFun g q x) (gradientFun g q x) := by ring
      _ = _ := by rw [hsq]
  have h := finrank_mul_normGradSq_gradient_energy_le_of_laplacian_eq_zero g hu hΔ
  change (Module.finrank ℝ E : ℝ) * normGradSqFun g e x ≤
    4 * ((Module.finrank ℝ E : ℝ) - 1) * normSq0S g x 2 (hessTensorAt g u x) * e x at h
  rw [hnorm] at h
  have hH : 0 ≤ normSq0S g x 2 (hessTensorAt g u x) := normSq0S_nonneg g x 2 _
  by_cases hn : Module.finrank ℝ E = 0
  · simp only [hn, Nat.cast_zero, zero_mul, zero_sub, neg_mul, one_mul] at h ⊢
    have hzero : normSq0S g x 2 (hessTensorAt g u x) = 0 := by
      obtain ⟨B, hB⟩ := exists_orthonormal_basis g x
      rw [normSq_hessTensorAt_eq_sum_sq_of_orthonormalBasis g u x B hB]
      have : IsEmpty (Fin (Module.finrank ℝ E)) := by rw [hn]; infer_instance
      simp
    rw [hzero]
    norm_num
  · have hn1 : (1 : ℝ) ≤ Module.finrank ℝ E := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hp : 0 < 4 * (ε + e x) :=
      mul_pos (by norm_num) (add_pos_of_pos_of_nonneg hε (normGradSqFun_nonneg g u x))
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hn1) hH) hε.le]

end DifferentialGeometry
