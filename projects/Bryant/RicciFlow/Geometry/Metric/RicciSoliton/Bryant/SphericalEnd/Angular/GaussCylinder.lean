/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.CylindricalCurvature

/-! # Tangential sectional curvatures from the cylindrical curvature components

The comparison tensor is the constant-curvature tensor of the metric
restricted to the hyperplane normal to the cylinder axis. Contraction with
arbitrary horizontal vectors controls all tangent two-planes in one estimate.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology

namespace BryantBlueprint.NormalEndChart
local notation "V" => Euc 4
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
  (g : SmoothRiemannianMetric I₄ M) (p : M)

private def transverseForm (N X Y : TangentSpace I₄ p) :=
  g.inner p X Y - g.inner p X N * g.inner p Y N

private def cylinderTensor (N : TangentSpace I₄ p) : Tensor0SSpace 4 I₄ p :=
  (show ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I₄ p) ℝ from
  { toFun := fun z =>
      (1/4) * (transverseForm g p N (z 0) (z 3) * transverseForm g p N (z 1) (z 2) -
        transverseForm g p N (z 0) (z 2) * transverseForm g p N (z 1) (z 3))
    map_update_add' := by
      let dc : DecidableEq (Fin 4) := inferInstance
      intro d
      cases Subsingleton.elim dc d
      intro z i u v
      fin_cases i <;> simp [dc, transverseForm, Function.update, add_apply] <;> ring
    map_update_smul' := by
      let dc : DecidableEq (Fin 4) := inferInstance
      intro d
      cases Subsingleton.elim dc d
      intro z i c v
      fin_cases i <;> simp [dc, transverseForm, Function.update, smul_apply] <;> ring
    cont := by
      unfold transverseForm
      fun_prop })

private theorem transverseForm_basis (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p))
    (he : BryantComparison.IsMetricOrthonormal g p e) (i j : Fin 4) :
    transverseForm g p (e 0) (e i) (e j) = horizontalDelta i j := by
  unfold transverseForm horizontalDelta
  rw [he i j, he i 0, he j 0]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp_all [eq_comm]

/-- If all 256 components in a normal-adapted orthonormal frame differ from the
cylindrical ones by at most `ε`, the tangential sectional numerator differs from
one quarter of the Gram determinant by at most `16 ε |U|² |W|²`. -/
theorem cylindrical_sectional_estimate
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p))
    (he : BryantComparison.IsMetricOrthonormal g p e)
    {r ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i j k l : Fin 4,
      |r * metricRm04StandardAt g p (e i) (e j) (e k) (e l) -
        cylinderCurvatureEntry i j k l| ≤ ε)
    (U W : TangentSpace I₄ p) (hU : g.inner p U (e 0) = 0) (hW : g.inner p W (e 0) = 0) :
    |r * metricRm04StandardAt g p U W W U -
      (1/4)*(g.inner p U U * g.inner p W W - g.inner p U W * g.inner p U W)| ≤
        16*ε*(g.inner p U U * g.inner p W W) := by
  let A := r • metricRm04At g p - cylinderTensor g p (e 0)
  have hA (a : Fin 4 → Fin 4) : |component0S e A a| ≤ ε := by
    change |r * (metricRm04At g p) (fun i => e (a i)) -
      (1/4)*(transverseForm g p (e 0) (e (a 0)) (e (a 3)) *
        transverseForm g p (e 0) (e (a 1)) (e (a 2)) -
        transverseForm g p (e 0) (e (a 0)) (e (a 2)) *
        transverseForm g p (e 0) (e (a 1)) (e (a 3)))| ≤ _
    simp only [transverseForm_basis g p e he]
    have hv : (fun i => e (a i)) = vec4 (I := I₄) (e (a 0)) (e (a 1)) (e (a 2)) (e (a 3)) := by
      funext i
      fin_cases i <;> rfl
    rw [hv]
    exact h (a 0) (a 1) (a 2) (a 3)
  have hS : √(normSq0S g p 4 A) ≤ 16*ε := by
    apply (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    rw [normSq0S_identity_eq_sum_sq g p 4 e (metricInverseInBasis_of_orthonormal g e he)]
    calc
      _ ≤ ∑ _a : Fin 4 → Fin 4, ε ^ 2 := by
        apply Finset.sum_le_sum
        intro a _
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hA a) 2
      _ = _ := by simp; ring
  have hval : A (vec4 (I := I₄) U W W U) =
      r * metricRm04StandardAt g p U W W U -
      (1/4)*(g.inner p U U * g.inner p W W - g.inner p U W * g.inner p U W) := by
    change _ - (1/4)*(transverseForm g p (e 0) U U * transverseForm g p (e 0) W W -
      transverseForm g p (e 0) U W * transverseForm g p (e 0) W U) = _
    simp only [transverseForm, hU, hW, mul_zero, sub_zero, g.symm p W U]
    rfl
  have hv := abs_apply_le_sqrt_normSq0S g p 4 e he A (vec4 (I := I₄) U W W U)
  rw [hval] at hv
  refine hv.trans ?_
  have hu := metric_inner_self_nonneg g p U
  have hw := metric_inner_self_nonneg g p W
  have hprod : (∏ i, √(g.inner p (vec4 (I := I₄) U W W U i) (vec4 (I := I₄) U W W U i))) =
      g.inner p U U * g.inner p W W := by
    simp only [Fin.prod_univ_four]
    change √(g.inner p U U) * √(g.inner p W W) * √(g.inner p W W) * √(g.inner p U U) = _
    calc
      _ = (√(g.inner p U U))^2 * (√(g.inner p W W))^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hu, Real.sq_sqrt hw]
  rw [hprod]
  exact mul_le_mul_of_nonneg_right hS (mul_nonneg hu hw)

end BryantBlueprint.NormalEndChart
