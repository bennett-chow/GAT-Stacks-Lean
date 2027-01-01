/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ChernFlux.VolumeForm

/-! The contraction of a skew curvature endomorphism against the oriented
four-volume, in a frame adapted to a distinguished normal. -/
noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.FourManifold.Chern

variable {T : Type*} [AddCommGroup T] [Module ℝ T]
local notation "Idx" => Fin 4

/-- Expansion of a four-dimensional determinant along its first basis vector. -/
theorem det_normal_triple (b : Module.Basis Idx ℝ T) (u v w : T) :
    b.det ![b 0,u,v,w] =
      b.repr u 1 * (b.repr v 2 * b.repr w 3 - b.repr v 3 * b.repr w 2) -
      b.repr u 2 * (b.repr v 1 * b.repr w 3 - b.repr v 3 * b.repr w 1) +
      b.repr u 3 * (b.repr v 1 * b.repr w 2 - b.repr v 2 * b.repr w 1) := by
  rw [Module.Basis.det_apply,Matrix.det_succ_column_zero,Fin.sum_univ_four]
  norm_num [Module.Basis.toMatrix_apply, Matrix.det_fin_three,Matrix.submatrix_apply]
  ring

/-- Axial contraction of a skew ambient endomorphism with the tangent three-plane
of the distinguished normal. The defining sum uses the full ambient frame. -/
def angularCurvatureTrace (b : Module.Basis Idx ℝ T) (N u : T) (R : T → T) : ℝ :=
  -(∑ i, b.det ![N,u,b i,R (b i)]) / 2

/-- In an adapted frame the contraction is exactly the three terms θₐΩᵦ𝒸.
The factor and sign follow from the two ordered placements of each plane. -/
theorem angularCurvatureTrace_normal (b : Module.Basis Idx ℝ T) (u : T) (R : T → T)
    (hs : ∀ i j, b.repr (R (b i)) j = -b.repr (R (b j)) i) :
    angularCurvatureTrace b (b 0) u R =
      b.repr u 1 * b.repr (R (b 3)) 2 +
      b.repr u 2 * b.repr (R (b 1)) 3 + b.repr u 3 * b.repr (R (b 2)) 1 := by
  unfold angularCurvatureTrace
  simp only [Fin.sum_univ_four,det_normal_triple,Module.Basis.repr_self,Finsupp.single_apply]
  simp (config := { decide := true }) only [ite_true,ite_false,one_mul,zero_mul,sub_zero,
    zero_sub,mul_zero,zero_add,add_zero,mul_neg]
  rw [hs 2 3,hs 3 1,hs 1 2]
  ring

end DifferentialGeometry.FourManifold.Chern
