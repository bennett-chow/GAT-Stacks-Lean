/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.GradientKato

/-! The actual Laplacian density away from harmonic-gradient critical points. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- The actual square root of a smooth function is smooth on its positive locus. -/
theorem contMDiffOn_sqrt_pos_locus {e : M → ℝ} (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => Real.sqrt (e x)) {x | 0 < e x} := by
  intro x hx
  exact ((Real.contDiffAt_sqrt hx.ne').contMDiffAt.comp x he.contMDiffAt).contMDiffWithinAt

omit [I.Boundaryless] [T2Space M] in
/-- The genuine square-root Laplacian formula on the positive locus. No smoothness
is asserted at zeros of the nonnegative function. -/
theorem laplacian_sqrt_eq_of_pos (g : SmoothRiemannianMetric I M) {e : M → ℝ}
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (he0 : ∀ y, 0 ≤ e y) {x : M} (hx : 0 < e x) :
    laplacian (LeviCivita g) g (fun y => Real.sqrt (e y)) x =
      (laplacian (LeviCivita g) g e x -
        2 * normGradSqFun g (fun y => Real.sqrt (e y)) x) / (2 * Real.sqrt (e x)) := by
  let q := fun y => Real.sqrt (e y)
  let U := {y | 0 < e y}
  have hU : IsOpen U := isOpen_lt continuous_const he.continuous
  have hq := contMDiffOn_sqrt_pos_locus he
  have hqx : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ q x := hq.contMDiffAt (hU.mem_nhds hx)
  have hqnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) q y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (hq.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hprod := laplacian_mul_at (LeviCivita g) g hqnear hqnear
    ((gradientFun_contMDiffAt g hqx).mdifferentiableAt (by simp))
    ((gradientFun_contMDiffAt g hqx).mdifferentiableAt (by simp)) (x := x)
  have hfun : (fun y => q y * q y) = e :=
    funext fun y => Real.mul_self_sqrt (he0 y)
  rw [hfun] at hprod
  change laplacian (LeviCivita g) g e x = q x * laplacian (LeviCivita g) g q x +
    q x * laplacian (LeviCivita g) g q x + 2 * normGradSqFun g q x at hprod
  apply (eq_div_iff (mul_pos (by norm_num) (Real.sqrt_pos.mpr hx)).ne').mpr
  change laplacian (LeviCivita g) g q x * (2 * q x) = _
  linarith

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

/-- Away from critical points, the harmonic-gradient length has the actual
Bochner density, including the Ricci term and the norm-gradient correction. -/
theorem laplacian_gradient_norm_eq_of_harmonic
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) {U : Set M} (hU : IsOpen U)
    (hharm : ∀ y ∈ U, laplacian (LeviCivita g) g u y = 0)
    {x : M} (hx : x ∈ U) (hpos : 0 < normGradSqFun g u x) :
    laplacian (LeviCivita g) g (fun y => Real.sqrt (normGradSqFun g u y)) x =
      (normSq0S g x 2 (hessTensorAt g u x) +
        ricciTensor g x (gradFun g u x) (gradFun g u x) -
        normGradSqFun g (fun y => Real.sqrt (normGradSqFun g u y)) x) /
          Real.sqrt (normGradSqFun g u x) := by
  have he := normGradSqFun_contMDiff g hu
  have hzero : gradFun g (ΔG g ⟨u, hu⟩) x = 0 :=
    gradFun_eq_zero_of_eventuallyEq_zero g (by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [← laplacian_levi_eq g hu]
      exact hharm y hy)
  have hb := bochner_pointwise_concrete_metric g hu x
  rw [hzero, map_zero, mul_zero, add_zero, ← hessian_norm_eq g hu x,
    ← laplacian_levi_eq g he] at hb
  rw [laplacian_sqrt_eq_of_pos g he (normGradSqFun_nonneg g u) hpos, hb]
  field_simp [(Real.sqrt_pos.mpr hpos).ne']

end DifferentialGeometry
