/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.HorizontalHodgeRicci
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross

/-! # The four-dimensional Ricci norm in a horizontal sectional frame -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Bundle DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators Matrix
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]


/-- Exact radial correction in an actual orthonormal four-frame. The first
basis vector is the unit normal and the last three span its orthogonal plane. -/
theorem ricci_norm_sq_in_horizontal_sectional_frame
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    let A := pointwiseHorizontalHodgeMatrix g x (fun i => b i.succ)
    let n := ricciTensor g x (b 0) (b 0)
    let R := fun i j : Fin 3 => metricRm04 g x ![b 0,b i.succ,b j.succ,b 0]
    normSq0S g x 2 (metricRicciAt g x) =
      n ^ 2 + 2 * (∑ i : Fin 3, ricciTensor g x (b 0) (b i.succ) ^ 2) +
        ∑ i : Fin 3, ∑ j : Fin 3,
          ((metricScalarAt g x / 2 - n) * (if i = j then 1 else 0) - A i j + R i j) ^ 2 := by
  classical
  intro A n R
  let c := fun i j : Fin 4 => ricciTensor g x (b i) (b j)
  have hv (i j : Fin 4) :
      (fun a : Fin 2 => if a = 0 then b i else b j) = vec2 (I := I) (b i) (b j) := by
    funext a
    fin_cases a <;> simp [vec2]
  have hn : normSq0S g x 2 (metricRicciAt g x) = ∑ i, ∑ j, (c i j) ^ 2 := by
    rw [normSq0S_two_eq_coord g x b _ (metricInverseInBasis_of_orthonormal g b hb)]
    simp only [hv,metricRicciAt_apply_eq_ricciTensor,identityInvMetric,diagonalInvMetric,c]
    simp [mul_ite,ite_mul,pow_two]
  have hH (i j : Fin 3) : c i.succ j.succ =
      (metricScalarAt g x / 2 - n) * (if i = j then 1 else 0) - A i j + R i j := by
    have h := pointwiseHorizontalHodgeMatrix_eq_horizontalRicci g x b hb i j
    dsimp only [c,n,A,R]
    linarith only [h]
  have hcross (i : Fin 3) : c i.succ 0 = c 0 i.succ := ricciTensor_symm g x _ _
  rw [hn]
  change _ = (c 0 0)^2 + 2 * (∑ i : Fin 3, (c 0 i.succ)^2) + _
  simp only [← hH,Fin.sum_univ_succ,hcross]
  ring


/-- In a four-frame with vanishing radial Ricci entries and radial sectional
block, the ambient Ricci reaction equals minus twice the horizontal defect. -/
theorem scalarReaction_eq_horizontalTrace_of_radial_zero
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hn : ∀ i, ricciTensor g x (b 0) (b i) = 0)
    (hR : ∀ i j : Fin 3, metricRm04 g x ![b 0,b i.succ,b j.succ,b 0] = 0) :
    let A := pointwiseHorizontalHodgeMatrix g x (fun i => b i.succ)
    2 * normSq0S g x 2 (metricRicciAt g x) - metricScalarAt g x ^ 2 =
      -2 * (A.trace ^ 2 - (A * A).trace) := by
  intro A
  have hH (i j : Fin 3) : A i j =
      metricScalarAt g x / 2 * (if i = j then 1 else 0) -
        ricciTensor g x (b i.succ) (b j.succ) := by
    simpa only [A,hn,hR,sub_zero,add_zero] using
      pointwiseHorizontalHodgeMatrix_eq_horizontalRicci g x b hb i j
  have hS : metricScalarAt g x = 2 * A.trace := by
    have hs := metricScalarAt_eq_orthonormal_trace g x b hb
    rw [Fin.sum_univ_succ,hn,zero_add,Fin.sum_univ_three] at hs
    simp only [Matrix.trace,Fin.sum_univ_three,Matrix.diag,hH,ite_eq_left,mul_one]
    linarith only [hs]
  have hs (i j : Fin 3) : A j i = A i j :=
    (pointwiseHorizontalHodgeMatrix_isHermitian g x (fun k => b k.succ)).apply i j
  rw [ricci_norm_sq_in_horizontal_sectional_frame g x b hb]
  change 2 * (_ + _ + ∑ i : Fin 3, ∑ j : Fin 3,
    ((metricScalarAt g x / 2 - _) * (if i = j then 1 else 0) - A i j + _) ^ 2) - _ = _
  simp only [hn,hR,sub_zero,add_zero,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,
    mul_zero,zero_add,hS,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_three]
  norm_num
  rw [hs 0 1,hs 0 2,hs 1 2]
  ring

end RicciFlow.VolumeDichotomy
