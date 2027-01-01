/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiSpectral
import RicciFlow.VolumeDichotomy.SignedPrincipalLineOverlap

/-! # The actual smooth tensor eigenfield selects the simple principal line -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set Matrix DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem exterior_tensor_second_basis (x : M) (A : Tensor0SSpace 2 I x)
    (c : Module.Basis (Fin 4) ℝ (TangentSpace I x)) (U v : TangentSpace I x) :
    A ![U, v] = ∑ i, c.repr v i * A ![U, c i] := by
  have heq : ∀ W : TangentSpace I x,
      Function.update ![U, 0] (1 : Fin 2) W = ![U, W] := by
    intro W; ext i; fin_cases i <;> simp
  have hs := A.toMultilinearMap.map_update_sum Finset.univ (1 : Fin 2)
    (fun i => c.repr v i • c i) ![U, 0]
  simp only [heq, c.sum_repr] at hs
  have hs' : A ![U, v] = ∑ i, A ![U, c.repr v i • c i] := hs
  rw [hs']
  apply Finset.sum_congr rfl
  intro i _
  simpa only [heq, smul_eq_mul] using A.map_update_smul ![U, 0] (1 : Fin 2) (c.repr v i) (c i)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- A genuine unit horizontal tensor eigenvector lies in the unique top line,
including a zero top eigenvalue and a repeated lower eigenvalue. -/
theorem exterior_unit_above_lower_tensor_eigenvector_sign
    (g : SmoothRiemannianMetric I M) (x : M)
    (c : Module.Basis (Fin 4) ℝ (TangentSpace I x)) (μ : Fin 3 → ℝ)
    (hON : ∀ i j, g.inner x (c i) (c j) = if i = j then 1 else 0)
    (A : Tensor0SSpace 2 I x)
    (hA : ∀ i j, A ![c i, c j] = Matrix.diagonal (Fin.cons 0 μ) i j)
    (v : TangentSpace I x) (hh : g.inner x v (c 0) = 0)
    (hu : g.inner x v v = 1) (ho : μ 1 ≤ μ 2) (w : ℝ) (hgap : μ 2 < w)
    (he : ∀ U, A ![U, v] = w * g.inner x U v) :
    w = μ 0 ∧ (v = c 1 ∨ v = -(c 1)) := by
  let d : Fin 4 → ℝ := Fin.cons 0 μ
  have hr (i : Fin 4) : c.repr v i = g.inner x v (c i) := by
    have h := congrArg (fun z => g.inner x z (c i)) (c.sum_repr v)
    simpa only [map_sum, _root_.sum_apply, map_smul, _root_.smul_apply, smul_eq_mul,
      hON, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h
  have hrow (i : Fin 4) : A ![c i, v] = d i * c.repr v i := by
    rw [exterior_tensor_second_basis x A c]
    simp_rw [hA]
    fin_cases i <;> simp [d, Matrix.diagonal_apply, mul_comm]
  have hl (i : Fin 4) (hi : d i < w) : c.repr v i = 0 := by
    have h := he (c i)
    rw [hrow, g.symm, ← hr] at h
    nlinarith only [h, hi]
  have h0 : c.repr v 0 = 0 := (hr 0).trans hh
  have h2 := hl 2 (show d 2 < w from ho.trans_lt hgap)
  have h3 := hl 3 (show d 3 < w from hgap)
  let t := c.repr v 1
  have ht : t • c 1 = v := by
    simpa only [Fin.sum_univ_four, h0, h2, h3, zero_smul, zero_add, add_zero, t] using c.sum_repr v
  have hunit := hu
  rw [← ht] at hunit
  simp only [map_smul, _root_.smul_apply, smul_eq_mul, hON, ite_true] at hunit
  have htne : t ≠ 0 := by intro hz; simp [hz] at hunit
  have htop := he (c 1)
  rw [hrow, g.symm, ← hr] at htop
  change μ 0 * t = w * t at htop
  have hz : (μ 0-w)*t = 0 := by nlinarith only [htop]
  have hw : w = μ 0 := (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right htne)).symm
  refine ⟨hw, ?_⟩
  rcases sq_eq_one_iff.mp (show t^2 = 1 by nlinarith only [hunit]) with h | h
  · left; simpa [h] using ht.symm
  · right; simpa [h] using ht.symm

end RicciFlow.VolumeDichotomy
