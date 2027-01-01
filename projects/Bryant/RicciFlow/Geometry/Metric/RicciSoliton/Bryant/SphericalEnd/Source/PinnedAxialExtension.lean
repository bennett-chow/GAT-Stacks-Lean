/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedParallelProjector
import RicciFlow.Geometry.Manifold.ZeroDerivative
import DifferentialGeometry.Topology.Manifold.LocalExtrema

/-! # The axial isometry relating two local cylinder markings -/
noncomputable section
open Set Filter Topology Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Topology Manifold ContDiff
namespace BryantBlueprint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Two smooth real functions with the same squared differential and one
unit gradient induce axial coordinates related by a locally constant sign
and translation. -/
theorem axial_placements_of_equal_square_differentials (g : SmoothRiemannianMetric I M)
    (f h : C^∞⟮I, M; ℝ⟯) (hunit : ∀ p, mvfderiv I f p (gradFun g f p) = 1)
    (hEq : ∀ p (u v : TangentSpace I p), mvfderiv I h p u * mvfderiv I h p v =
      mvfderiv I f p u * mvfderiv I f p v) :
    ∃ ε c : M → ℝ, IsLocallyConstant ε ∧ IsLocallyConstant c ∧
      (∀ p, ε p = 1 ∨ ε p = -1) ∧ ∀ p, h p = ε p * f p + c p := by
  let X : ContMDiffSection I E ∞ (TangentSpace I : M → _) :=
    ⟨gradFun g f,gradFun_contMDiff_total g f.contMDiff⟩
  let Y : ContMDiffSection I E ∞ (TangentSpace I : M → _) :=
    ⟨gradFun g h,gradFun_contMDiff_total g h.contMDiff⟩
  let ε := fun p => g.inner p (Y p) (X p)
  have he (p) : ε p = mvfderiv I h p (X p) := gradFun_metricDual_mvfderiv g h p (X p)
  have hu (p) : mvfderiv I f p (X p) = 1 := hunit p
  have hσ (p) : ε p = 1 ∨ ε p = -1 := by
    have h := hEq p (X p) (X p)
    rw [← he, hu] at h
    exact (sq_eq_one_iff.mp (by nlinarith only [h] : ε p ^ 2 = 1))
  have hcont : Continuous ε := (contMDiff_g_inner_of_smooth_sections g Y X).continuous
  have hloc : IsLocallyConstant ε := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro p
    filter_upwards [hcont.continuousAt (Metric.ball_mem_nhds (ε p) zero_lt_one)] with q hq
    change dist (ε q) (ε p) < 1 at hq
    rcases hσ p with hp | hp <;> rcases hσ q with h | h <;>
      simp_all [Real.dist_eq] <;> norm_num at hq
  let c := fun p => h p - ε p * f p
  have hε (x) : MDifferentiableAt I 𝓘(ℝ) ε x :=
    (contMDiff_g_inner_of_smooth_sections g Y X).mdifferentiableAt (by simp)
  have hc : IsLocallyConstant c := by
    apply Manifold.isLocallyConstant_of_mvfderiv_eq_zero (I := I)
    · intro p
      exact (h.contMDiff.mdifferentiableAt (by simp)).sub
        ((hε p).mul (f.contMDiff.mdifferentiableAt (by simp)))
    intro p
    have hmax : IsLocalMax ε p := (hloc.eventually_eq p).mono fun _ h => h.le
    have hz := hmax.mvfderiv_eq_zero (I := I) BoundarylessManifold.isInteriorPoint
    ext v
    change mvfderiv I ((h : M → ℝ) - (ε * (f : M → ℝ))) p v = 0
    rw [mvfderiv_sub (h.contMDiff.mdifferentiableAt (by simp))
      ((hε p).mul (f.contMDiff.mdifferentiableAt (by simp))), sub_apply]
    have hmul := mvfderiv_mul_at v (hε p) (f.contMDiff.mdifferentiableAt (by simp))
    change mvfderiv I (ε * (f : M → ℝ)) p v = _ at hmul
    rw [hmul,hz]
    have hprod := hEq p v (X p)
    rw [← he, hu, mul_one] at hprod
    simp only [zero_apply, mul_zero, add_zero]
    rcases hσ p with hp | hp <;> rw [hp] at hprod ⊢ <;> linarith
  exact ⟨ε,c,hloc,hc,hσ,fun p => by dsimp only [c]; ring⟩

end BryantBlueprint
