/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.AngularField.Pointwise
import RicciFlow.CheegerNaber2015.FourManifold.ChernTransgression.Principal

/-! Evaluation of the intrinsic Chern vector on the boundary normal via a
principal basis at the evaluation point. The basis need not extend as a
principal frame on a neighborhood. -/
noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.FourManifold.Chern
open DifferentialGeometry.Geometry.Connection Geometry.Curvature Geometry.Riemannian Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] {g : SmoothRiemannianMetric I M}
local notation "Sec" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯

/-- The genuine scalar normal flux for a pointwise principal basis is the
Chern boundary polynomial in the three principal curvatures and complementary
ambient sectional curvatures. -/
theorem IsAngularVectorAt.inner_normal_of_principal {N : Sec} {x : M} {z : TangentSpace I x}
    (hz : IsAngularVectorAt g N x z) (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) (hn : N x = b 0)
    (κ : Fin 3 → ℝ) (hp : ∀ i : Fin 3, (LeviCivita g) N x (b i.succ) = κ i • b i.succ) :
    g.inner x (N x) z = chernBoundaryPolynomial κ
      (fun i => sectionalCurvature g x (b (i+1).succ) (b (i+2).succ)) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let t (i : Fin 3) := b i.succ
  let R (i j : Fin 3) := riemannOp (LeviCivita g) x (t i) (t j)
  have hcoord (w : TangentSpace I x) (i : Fin 4) : b.repr w i = g.inner x (b i) w := by
    rw [basis_repr_eq_sum_inv_inner g x _ identityInvMetric
      (metricInverseInBasis_of_orthonormal g _ hb)]
    simp [identityInvMetric,diagonalInvMetric,g.symm x w]
  have hs (i j : Fin 3) (a c : Fin 4) : b.repr (R i j (b a)) c = -b.repr (R i j (b c)) a := by
    rw [hcoord,hcoord,g.symm x (b c)]
    exact eq_neg_of_add_eq_zero_left (riemannOp_metric_skew g x (t i) (t j) (b a) (b c))
  have hk (i j : Fin 3) (hij : i ≠ j) : b.repr (R i j (t j)) i.succ =
      sectionalCurvature g x (t i) (t j) := by
    rw [sectionalCurvature_eq_metricRm04StandardAt_of_unit_orthogonal g x _ _
      (by simp [t,hb]) (by simp [t,hb]) (by simp [t,hb,hij]),hcoord]
    exact (rm04_eq_inner_riem ..).symm
  have he := hz b hb t
  have hdet : b.det (Fin.cons z t) = b.repr z 0 := by
    change b.det (Matrix.vecCons z ((0 : Fin 4).removeNth b)) = _
    rw [← b.det.neg_one_pow_smul_map_insertNth,Fin.insertNth_removeNth,
      OrthonormalFourFrame.basis_det_update]
    simp
  rw [hn,← hcoord,← hdet,he,angularValue,hn]
  change ((∑ k : Fin 3, angularCurvatureTrace b (b 0) ((LeviCivita g) N x (t k))
    (R (k+1) (k+2))) + _) / _ = _
  have hP (i : Fin 3) : (LeviCivita g) N x (t i) = κ i • b i.succ := hp i
  simp only [hP,Fin.sum_univ_three,angularCurvatureTrace_normal b _ _ (hs _ _),
    det_normal_triple, map_smul, Finsupp.smul_apply,smul_eq_mul,Module.Basis.repr_self,
    Finsupp.single_apply,chernBoundaryPolynomial]
  have h1 := hk 1 2 (by decide)
  have h2 := hk 2 0 (by decide)
  have h3 := hk 0 1 (by decide)
  change b.repr (R 1 2 (b 3)) 2 = _ at h1
  change b.repr (R 2 0 (b 1)) 3 = _ at h2
  change b.repr (R 0 1 (b 2)) 1 = _ at h3
  change _ = (2*κ 0*κ 1*κ 2 + (κ 0*sectionalCurvature g x (t 1) (t 2) +
    κ 1*sectionalCurvature g x (t 2) (t 0) + κ 2*sectionalCurvature g x (t 0) (t 1))) /
    (4*Real.pi^2)
  rw [← h1,← h2,← h3]
  simp (config := { decide := true }) only [ite_true,ite_false,mul_one,mul_zero,
    zero_mul,zero_add,add_zero,sub_zero]
  norm_num only [Fin.reduceAdd,Fin.isValue]
  ring

end DifferentialGeometry.FourManifold.Chern
