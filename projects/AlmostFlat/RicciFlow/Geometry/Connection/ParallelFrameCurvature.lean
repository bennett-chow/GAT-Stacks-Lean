/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.ParallelFrame
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Sections

/-! # Actual flatness of a connection with a full parallel frame

The smooth-section curvature commutator vanishes on every parallel frame
vector. The actual basis spans each tangent fiber, so the curvature operator
vanishes on every vector. No holonomy or curvature conclusion is assumed.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.SmoothOrthonormalParallelism
open Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]
  {ι : Type*} [Finite ι] [DecidableEq ι]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The actual curvature operator of a smooth connection with a full global
parallel frame is zero. -/
theorem riemannOp_eq_zero (P : SmoothOrthonormalParallelism I M ι)
    [CovariantDerivative.ContMDiffCovariantDerivative P.connection ∞] (x : M) :
    riemannOp P.connection x = 0 := by
  let := Fintype.ofFinite ι
  ext u v w
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x u
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x v
  have hi (i : ι) : riemannOp P.connection x u v (P.frame i x) = 0 := by
    rw [← hX, ← hY,
      riemannOp_apply_smooth P.connection X.contMDiff Y.contMDiff (P.frame i).contMDiff]
    change P.connection (fun y => P.connection (P.frame i) y (Y y)) x (X x) -
      P.connection (fun y => P.connection (P.frame i) y (X y)) x (Y x) -
      P.connection (P.frame i) x (VectorField.mlieBracket I X Y x) = 0
    simp only [P.parallel, zero_apply]
    change (P.connection 0 x) (X x) - (P.connection 0 x) (Y x) - 0 = 0
    rw [P.connection.zero]
    simp
  let b := P.isFrame.toBasisAt (x := x) (mem_univ x)
  have hw : w = ∑ i, b.repr w i • P.frame i x := by
    simpa only [b, IsLocalFrameOn.toBasisAt_coe] using (b.sum_repr w).symm
  rw [hw]
  simp only [map_sum, map_smul, hi, zero_apply, smul_zero, Finset.sum_const_zero]

end DifferentialGeometry.SmoothOrthonormalParallelism
