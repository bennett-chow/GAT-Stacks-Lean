/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.HessianBound
import DifferentialGeometry.Geometry.Comparison.Hessian.AlongGeodesic
import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Geometry.Manifold.Metrizable

/-! Uniform second-order bounds for a smooth scalar test function, with
the pointwise gradient norm as the exact first-order coefficient. -/

noncomputable section
open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlow.Geometry

private theorem scalar_taylor_bound (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    {L C : ℝ} (hL : 0 < L)
    (hC : ∀ r ∈ Icc 0 L, |iteratedDeriv 2 F r| ≤ C) :
    |F L - F 0| ≤ |deriv F 0| * L + C * L ^ 2 := by
  have hrem := taylor_mean_remainder_bound (n := 1) (a := 0) (b := L) (x := L)
    hL.le (hF.of_le (by simp)).contDiffOn ⟨hL.le, le_rfl⟩ (fun r hr => by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hL)
        (hF.of_le (by simp)).contDiffAt hr, Real.norm_eq_abs]
      exact hC r hr)
  have hpoly : taylorWithinEval F 1 (Icc 0 L) 0 L = F 0 + L * deriv F 0 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, taylorWithinEval_succ, taylor_within_zero_eval,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hL)
        (hF.of_le (by simp)).contDiffAt ⟨le_rfl, hL.le⟩]
    simp only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, mul_one,
      inv_one, sub_zero, pow_one, one_mul, iteratedDeriv_one, smul_eq_mul]
  rw [hpoly, Real.norm_eq_abs] at hrem
  norm_num only [Nat.factorial_one, Nat.cast_one, sub_zero, div_one] at hrem
  calc
    |F L - F 0| = |(F L - (F 0 + L * deriv F 0)) + L * deriv F 0| := by ring_nf
    _ ≤ |F L - (F 0 + L * deriv F 0)| + |L * deriv F 0| := abs_add_le _ _
    _ ≤ C * L ^ 2 + |L * deriv F 0| := add_le_add hrem le_rfl
    _ = _ := by rw [abs_mul, abs_of_pos hL]; ring

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual gradient gives the sharp first-order coefficient, with one
quadratic remainder constant valid for every ordered pair of points. -/
theorem exists_smooth_test_quadratic_bound (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y,
      |f y - f x| ≤ Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) *
        (riemannianEDistOf g x y).toReal + C * (riemannianEDistOf g x y).toReal ^ 2 := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := inferInstance
  have hEnorm : IsMetricNorm (I := I) (M := M) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm g x v
  obtain ⟨C, hC, hH⟩ := Operator.exists_hessFun_abs_le_metric g f
  refine ⟨C, hC, fun x y => ?_⟩
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, abs_zero]
    positivity
  obtain ⟨γ, L, hL, hγ0, hγL, hγ, hgeo, hunit, _, hdist⟩ :=
    exists_smooth_unit_speed_minimizing_geodesic_between_points_of_ne g hEnorm x y hxy
  let F : ℝ → ℝ := f ∘ γ
  have hF : ContDiff ℝ ∞ F := contMDiff_iff_contDiff.mp (f.contMDiff.comp hγ)
  have hsecond (r : ℝ) (_ : r ∈ Icc 0 L) : |iteratedDeriv 2 F r| ≤ C := by
    rw [iteratedDeriv_eq_iterate, deriv2_comp_geo g f.contMDiff hγ hgeo]
    have hu : g.inner (γ r) (mfderiv 𝓘(ℝ, ℝ) I γ r 1)
        (mfderiv 𝓘(ℝ, ℝ) I γ r 1) = 1 := hunit r
    have hh := hH (γ r) (mfderiv 𝓘(ℝ, ℝ) I γ r 1)
    rw [hu, mul_one] at hh
    exact hh
  have hfirst : |deriv F 0| ≤
      Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) := by
    rw [deriv_comp_eq_inner_grad_velocity g f.contMDiff hγ]
    have hcs := g.abs_metric_inner_le_sqrt_metric_quadratic (γ 0)
      (gradFun g f (γ 0)) (mfderiv 𝓘(ℝ, ℝ) I γ 0 1)
    have hu : g.inner (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 1)
        (mfderiv 𝓘(ℝ, ℝ) I γ 0 1) = 1 := hunit 0
    rw [hu, Real.sqrt_one, mul_one] at hcs
    exact hcs.trans_eq (congrArg
      (fun z => Real.sqrt (g.inner z (gradFun g f z) (gradFun g f z))) hγ0)
  have hd : (riemannianEDistOf g x y).toReal = L := by
    change (riemannianEDist I x y).toReal = L
    rw [hdist, ENNReal.toReal_ofReal hL.le]
  rw [hd]
  calc
    _ = |F L - F 0| := by simp only [F, Function.comp_apply, hγL, hγ0]
    _ ≤ |deriv F 0| * L + C * L ^ 2 := scalar_taylor_bound F hF hL hsecond
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hfirst hL.le) le_rfl

end RicciFlow.Geometry
