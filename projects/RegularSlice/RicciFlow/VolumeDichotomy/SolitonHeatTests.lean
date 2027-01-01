/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! # Intrinsic quadratic tests for the caloric soliton coordinate

For `H = F + 2t` in dimension four, the nonnegative quadratic test below
has heat residual `2 * (F - |∇H|²)`. All spatial operators are the pinned
intrinsic operators. Time derivatives are within an arbitrary time set,
so the statements also apply at one-sided slab endpoints. Heat comparison
and the canonical soliton identities are separate inputs.
-/

noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- Quadratic test used for simultaneous first and second heat moments. -/
def solitonHeatQuadratic {M : Type*} (H : ℝ → M → ℝ) (s b t : ℝ) (x : M) : ℝ :=
  (H t x - b) ^ 2 + 2 * (t - s) * H t x - 2 * (t ^ 2 - s ^ 2)

/-- The test is globally nonnegative on a forward slab whenever the potential
is nonnegative. No spatial boundedness assumption is needed. -/
theorem solitonHeatQuadratic_nonneg {M : Type*} (H : ℝ → M → ℝ)
    {s b t F : ℝ} (x : M) (hst : s ≤ t) (hF : 0 ≤ F)
    (hH : H t x = F + 2 * t) : 0 ≤ solitonHeatQuadratic H s b t x := by
  have hid : solitonHeatQuadratic H s b t x =
      (H t x - b) ^ 2 + 2 * (t - s) * F + 2 * (t - s) ^ 2 := by
    unfold solitonHeatQuadratic
    rw [hH]
    ring
  rw [hid]
  positivity

private theorem hasDerivAt_quadratic (b c d z : ℝ) :
    HasDerivAt (fun u : ℝ => (u - b) ^ 2 + c * u - d) (2 * (z - b) + c) z := by
  convert ((((hasDerivAt_id z).sub_const b).pow 2).add
    ((hasDerivAt_id z).const_mul c)).sub_const d using 1
  · rfl
  · norm_num

section Spatial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M] [IsManifold I ∞ M]

/-- Intrinsic spatial chain rule for a quadratic polynomial. -/
theorem laplacian_quadratic (cov : CovariantDerivative I E (TangentSpace I))
    (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (b c d : ℝ) (x : M) :
    laplacian cov g (fun y => (u y - b) ^ 2 + c * u y - d) x =
      (2 * (u x - b) + c) * laplacian cov g u x +
        2 * g.inner x (gradientFun g u x) (gradientFun g u x) := by
  let q : ℝ → ℝ := fun z => (z - b) ^ 2 + c * z - d
  have hq (z : ℝ) : HasDerivAt q (2 * (z - b) + c) z :=
    hasDerivAt_quadratic b c d z
  have hd : deriv q = fun z => 2 * (z - b) + c := funext fun z => (hq z).deriv
  have hdd : deriv (deriv q) (u x) = 2 := by
    rw [hd]
    simpa only [id_eq, mul_one] using
      ((((hasDerivAt_id (u x)).sub_const b).const_mul 2).add_const c).deriv
  have hr := laplacian_comp cov g (fun z => (hq z).differentiableAt)
    (show DifferentiableAt ℝ (deriv q) (u x) by rw [hd]; fun_prop)
    (hu.mdifferentiable (by simp))
    ((gradientFun_contMDiffAt_one g (hu.contMDiffAt.of_le (by simp))).mdifferentiableAt
      one_ne_zero)
  change laplacian cov g (fun y => q (u y)) x = _
  rw [hr, hdd, hd]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Spatial smoothness of the actual quadratic heat test. -/
theorem solitonHeatQuadratic_contMDiff (H : ℝ → M → ℝ) (s b t : ℝ)
    (hH : ContMDiff I 𝓘(ℝ) ∞ (H t)) :
    ContMDiff I 𝓘(ℝ) ∞ (solitonHeatQuadratic H s b t) := by
  exact (((hH.sub contMDiff_const).pow 2).add
    (contMDiff_const.mul hH)).sub contMDiff_const

/-- The quadratic test's spatial Laplacian with the genuine family slice. -/
theorem solitonHeatQuadratic_laplacian (cov : CovariantDerivative I E (TangentSpace I))
    (g : SmoothRiemannianMetric I M) (H : ℝ → M → ℝ) (s b t : ℝ)
    (hH : ContMDiff I 𝓘(ℝ) ∞ (H t)) (x : M) :
    laplacian cov g (solitonHeatQuadratic H s b t) x =
      (2 * (H t x - b) + 2 * (t - s)) * laplacian cov g (H t) x +
        2 * g.inner x (gradientFun g (H t) x) (gradientFun g (H t) x) :=
  laplacian_quadratic cov g hH b (2 * (t - s)) (2 * (t ^ 2 - s ^ 2)) x

/-- Caloricity of `H` produces the actual intrinsic heat residual. The time
set can be a closed slab; full two-sided differentiability is not required. -/
theorem solitonHeatQuadratic_hasDerivWithinAt
    (cov : CovariantDerivative I E (TangentSpace I))
    (g : SmoothRiemannianMetric I M) (H : ℝ → M → ℝ) (s b t : ℝ)
    (A : Set ℝ) (x : M) (F : ℝ)
    (hHspace : ContMDiff I 𝓘(ℝ) ∞ (H t))
    (hheat : HasDerivWithinAt (fun v => H v x) (laplacian cov g (H t) x) A t)
    (hH : H t x = F + 2 * t) :
    HasDerivWithinAt (fun v => solitonHeatQuadratic H s b v x)
      (laplacian cov g (solitonHeatQuadratic H s b t) x +
        2 * (F - g.inner x (gradientFun g (H t) x) (gradientFun g (H t) x))) A t := by
  have ht := (hasDerivAt_id t).hasDerivWithinAt (s := A)
  have hd := (((hheat.sub_const b).pow 2).add
    ((((ht.sub_const s).const_mul 2)).mul hheat)).sub
      (((ht.pow 2).sub_const (s ^ 2)).const_mul 2)
  convert hd using 1
  · rfl
  · rw [solitonHeatQuadratic_laplacian cov g H s b t hHspace x]
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    nlinarith [hH]

end Spatial
end RicciFlow.VolumeDichotomy
