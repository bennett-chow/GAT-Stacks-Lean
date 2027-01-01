import IndexTheory.Geometry.VolumeCurvatureTensor
import IndexTheory.Geometry.MetricFrameUnit
import IndexTheory.Geometry.EulerForm4
import DifferentialGeometry.Geometry.Curvature.MetricPairing

/-! # Quadratic normal curvature contraction and the Euler Pfaffian -/
noncomputable section
open Bundle Manifold Module DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff BigOperators
namespace IndexTheory.AngularForm

private theorem fourForm_frame_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E [⋀^Fin 4]→L[ℝ] ℝ) (e : Basis (Fin 4) ℝ E) (he : A e = 1)
    (i j k l : Fin 4) :
    A ![e i,e j,e k,e l] =
      Matrix.det (Matrix.of (fun a b : Fin 4 => if a = (![i,j,k,l] : Fin 4 → Fin 4) b then (1:ℝ) else 0)) := by
  have h := congrArg (fun L : E [⋀^Fin 4]→ₗ[ℝ] ℝ => L ![e i,e j,e k,e l])
    (A.toAlternatingMap.eq_smul_basis_det e)
  change A ![e i,e j,e k,e l] = A e * e.det ![e i,e j,e k,e l] at h
  rw [he,one_mul] at h
  rw [h,Basis.det_apply]
  congr 1
  ext a b
  fin_cases b <;> simp [Basis.toMatrix_apply,Finsupp.single_apply,eq_comm]

end IndexTheory.AngularForm

namespace IndexTheory.AngularForm
private theorem volume_matrix_contraction_first {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E [⋀^Fin 4]→L[ℝ] ℝ) (e : Basis (Fin 4) ℝ E) (he : A e = 1)
    (C : Fin 4 → Fin 4 → ℝ) (hC : ∀ i j, C j i = -C i j) (b : Fin 4) :
    (∑ j, ∑ i, A ![e 0,e b,e i,e j] * C i j) =
      2 * (if b = 1 then C 2 3 else if b = 2 then -C 1 3 else if b = 3 then C 1 2 else 0) := by
  simp_rw [fourForm_frame_eval A e he]
  fin_cases b <;>
    norm_num [Fin.sum_univ_succ,(Matrix.det_succ_row_zero (n := 3)),Matrix.det_fin_three,
      Matrix.submatrix_apply,Fin.succAbove,hC 2 3,hC 1 3,hC 1 2] <;> ring
end IndexTheory.AngularForm

namespace IndexTheory.AngularForm
variable {M : Type} [TopologicalSpace M]
  [ChartedSpace Euclidean4 M] [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

private theorem volumeCurvatureTensor_first_basis
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M)
    (e : Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hp : e.orientation = o.orientation x) (b : Fin 4)
    (X Y : TangentSpace 𝓘(ℝ, Euclidean4) x) :
    volumeCurvatureTensor g o x ![e 0,e b,X,Y] =
      2 * (if b = 1 then curvatureTwoFormAt g x (e 2) (e 3) ![X,Y]
        else if b = 2 then -curvatureTwoFormAt g x (e 1) (e 3) ![X,Y]
        else if b = 3 then curvatureTwoFormAt g x (e 1) (e 2) ![X,Y] else 0) := by
  have h := volume_matrix_contraction_first (metricVolumeFormAt g o x) e
    (metricVolumeFormAt_apply_basis g o x e he hp)
    (fun i j => curvatureTwoFormAt g x (e i) (e j) ![X,Y]) (fun i j => by
      rw [curvatureTwoFormAt_skew g x (e j) (e i), ContinuousAlternatingMap.neg_apply]) b
  rw [volumeCurvatureTensor_apply_orthonormal g o x e he]
  convert h using 1
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [curvatureTwoFormAt_apply]
  rfl

private theorem volumeCurvatureTensor_first_expand
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M)
    (e : Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hp : e.orientation = o.orientation x)
    (v X Y : TangentSpace 𝓘(ℝ, Euclidean4) x) :
    volumeCurvatureTensor g o x ![e 0,v,X,Y] =
      2 * (e.repr v 1 * curvatureTwoFormAt g x (e 2) (e 3) ![X,Y] -
        e.repr v 2 * curvatureTwoFormAt g x (e 1) (e 3) ![X,Y] +
        e.repr v 3 * curvatureTwoFormAt g x (e 1) (e 2) ![X,Y]) := by
  let L := (volumeCurvatureTensor g o x).toMultilinearMap.toLinearMap ![e 0,0,X,Y] 1
  have hL (w : TangentSpace 𝓘(ℝ, Euclidean4) x) :
      L w = volumeCurvatureTensor g o x ![e 0,w,X,Y] := by
    change volumeCurvatureTensor g o x (Function.update ![e 0,0,X,Y] 1 w) = _
    congr 1
    funext i
    fin_cases i <;> rfl
  have h := congrArg L (e.sum_repr v)
  simp only [_root_.map_sum,_root_.map_smul,smul_eq_mul] at h
  simp only [hL] at h
  rw [← h]
  simp only [Fin.sum_univ_succ,volumeCurvatureTensor_first_basis g o x e he hp]
  norm_num
  ring

private theorem basis_repr_curvature_first
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (e : Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (X Y : TangentSpace 𝓘(ℝ, Euclidean4) x) (i : Fin 4) :
    e.repr (riemannOp (LeviCivita g) x X Y (e 0)) i =
      -curvatureTwoFormAt g x (e 0) (e i) ![X,Y] := by
  have hc (v : TangentSpace 𝓘(ℝ, Euclidean4) x) :
      e.repr v i = g.inner x v (e i) := by
    have h := congrArg ((g.inner x).flip (e i)) (e.sum_repr v)
    simpa only [_root_.map_sum,_root_.map_smul,ContinuousLinearMap.flip_apply,he,
      smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using h
  rw [hc,curvatureTwoFormAt_apply,DifferentialGeometry.PDE.RicciFlow.metricRm04At_inner]
  change g.inner x (riemannOp (LeviCivita g) x X Y (e 0)) (e i) =
    -g.inner x (riemannOp (LeviCivita g) x X Y (e i)) (e 0)
  rw [g.symm x (riemannOp (LeviCivita g) x X Y (e i)) (e 0)]
  linarith [riemannOp_metric_skew g x X Y (e 0) (e i)]

end IndexTheory.AngularForm

namespace IndexTheory.AngularForm
variable {M : Type} [TopologicalSpace M]
  [ChartedSpace Euclidean4 M] [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

private theorem volumeCurvatureTensor_curvature_first
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M)
    (e : Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hp : e.orientation = o.orientation x)
    (X Y Z T : TangentSpace 𝓘(ℝ, Euclidean4) x) :
    volumeCurvatureTensor g o x ![e 0,riemannOp (LeviCivita g) x X Y (e 0),Z,T] =
      -2 * (curvatureTwoFormAt g x (e 0) (e 1) ![X,Y] *
          curvatureTwoFormAt g x (e 2) (e 3) ![Z,T] -
        curvatureTwoFormAt g x (e 0) (e 2) ![X,Y] *
          curvatureTwoFormAt g x (e 1) (e 3) ![Z,T] +
        curvatureTwoFormAt g x (e 0) (e 3) ![X,Y] *
          curvatureTwoFormAt g x (e 1) (e 2) ![Z,T]) := by
  rw [volumeCurvatureTensor_first_expand g o x e he hp]
  simp only [basis_repr_curvature_first g x e he]
  ring

/-- The quadratic normal-curvature alternation is independent of the unit
normal and is exactly the Levi–Civita Euler Pfaffian with its Chern coefficient. -/
theorem volumeCurvatureTensor_curvature_alternation
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M)
    (u : TangentSpace 𝓘(ℝ, Euclidean4) x) (hu : g.inner x u u = 1)
    (X Y Z T : TangentSpace 𝓘(ℝ, Euclidean4) x) :
    volumeCurvatureTensor g o x ![u,riemannOp (LeviCivita g) x X Y u,Z,T] -
      volumeCurvatureTensor g o x ![u,riemannOp (LeviCivita g) x X Z u,Y,T] +
      volumeCurvatureTensor g o x ![u,riemannOp (LeviCivita g) x X T u,Y,Z] +
      volumeCurvatureTensor g o x ![u,riemannOp (LeviCivita g) x Y Z u,X,T] -
      volumeCurvatureTensor g o x ![u,riemannOp (LeviCivita g) x Y T u,X,Z] +
      volumeCurvatureTensor g o x ![u,riemannOp (LeviCivita g) x Z T u,X,Y] =
      -(8 * Real.pi^2) * EulerForm.four g o x ![X,Y,Z,T] := by
  obtain ⟨e,he,hp,he0⟩ := exists_pos_metricOrthonormalBasis_first_eq g o x u hu
  rw [← he0]
  simp only [volumeCurvatureTensor_curvature_first g o x e he hp]
  rw [EulerForm.four_apply,EulerForm.fourAt_eq_framePfaffian g o x e he hp,
    ContinuousAlternatingMap.smul_apply,smul_eq_mul]
  simp only [MetricCurvature4.framePfaffianAt,ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.sub_apply,wedge_two_two_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  simp only [Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  field_simp
  ring

end IndexTheory.AngularForm
