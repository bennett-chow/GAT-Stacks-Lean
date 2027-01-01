/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ChernTransgression.AdaptedEuler
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! The oriented metric volume form in a smooth orthonormal four-frame is parallel
for the actual Levi-Civita connection. -/
noncomputable section
open Bundle ContinuousAlternatingMap
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.FourManifold.Chern.OrthonormalFourFrame
open DifferentialGeometry.DifferentialForm Geometry.Curvature Geometry.Connection
  Geometry.Riemannian Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] {g : SmoothRiemannianMetric I M}
local infixl:70 " ⋏ " => DifferentialForm.wedge

/-- The metric dual of the ith frame vector as an ordinary smooth one-form. -/
def coframe (F : OrthonormalFourFrame g) (i : Fin 4) : DifferentialForm I M 1 :=
  ofCotangent (fun x => g.inner x (F.field i x))
    (g.contMDiff.clm_bundle_apply (F.field i).contMDiff_toFun)

/-- The oriented metric volume as a smooth four-form on the frame neighborhood. -/
def volumeForm (F : OrthonormalFourFrame g) : DifferentialForm I M 4 :=
  (F.coframe 0 ⋏ F.coframe 1) ⋏ (F.coframe 2 ⋏ F.coframe 3)

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
theorem volumeForm_basis (F : OrthonormalFourFrame g) (x : M) : F.volumeForm x (F.basis x) = 1 := by
  let b := F.basis x
  have h (i j k l : Fin 4) :
      frameTwoForm ((F.coframe i ⋏ F.coframe j) x) b k l =
        (if i = k then (1 : ℝ) else 0) * (if j = l then 1 else 0) -
        (if i = l then 1 else 0) * (if j = k then 1 else 0) := by
    change wedgeProduct (F.coframe i x) (F.coframe j x) _ ![b k,b l] = _
    rw [wedge_one_one]
    change g.inner x (F.field i x) (b k) * g.inner x (F.field j x) (b l) -
      g.inner x (F.field i x) (b l) * g.inner x (F.field j x) (b k) = _
    simp only [b,F.basis_apply,F.orthonormal]
  change wedgeProduct ((F.coframe 0 ⋏ F.coframe 1) x)
    ((F.coframe 2 ⋏ F.coframe 3) x) _ b = _
  rw [wedge_two_apply_four_frame]
  norm_num [wedgeTwoOnFourFrame,h]

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
theorem volumeForm_apply (F : OrthonormalFourFrame g) (x : M) (v : Fin 4 → TangentSpace I x) :
    F.volumeForm x v = (F.basis x).det v := by
  have he := (F.volumeForm x).toAlternatingMap.eq_smul_basis_det (F.basis x)
  have h := DFunLike.congr_fun he v
  change F.volumeForm x v = F.volumeForm x (F.basis x) * (F.basis x).det v at h
  simpa only [F.volumeForm_basis,one_mul] using h

/-- Updating one vector in an ordered basis computes that diagonal coordinate. -/
theorem basis_det_update {T : Type*} [AddCommGroup T] [Module ℝ T]
    (b : Module.Basis (Fin 4) ℝ T) (i : Fin 4) (w : T) :
    b.det (Function.update b i w) = b.repr w i := by
  classical
  rw [Module.Basis.det_apply, Module.Basis.toMatrix_update, Module.Basis.toMatrix_self,
    ← Matrix.cramer_apply, Matrix.cramer_one]
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
theorem repr_eq_inner (F : OrthonormalFourFrame g) (x : M) (i : Fin 4)
    (w : TangentSpace I x) : (F.basis x).repr w i = g.inner x (F.field i x) w := by
  have hb (a b) : g.inner x (F.basis x a) (F.basis x b) = if a = b then 1 else 0 := by
    simp only [F.basis_apply,F.orthonormal]
  rw [basis_repr_eq_sum_inv_inner g x _ identityInvMetric
    (metricInverseInBasis_of_orthonormal g _ hb)]
  simp [identityInvMetric,diagonalInvMetric,F.basis_apply,g.symm x w]

/-- Covariant differentiation of the oriented metric volume vanishes in every direction. -/
theorem volumeForm_parallel (F : OrthonormalFourFrame g) (x : M) (w : TangentSpace I x) :
    (LeviCivita g).alternating 4 F.volumeForm x w = 0 := by
  let b := F.basis x
  let A := (LeviCivita g).alternating 4 F.volumeForm x w
  have h := CovariantDerivative.alternating_apply_of_mdifferentiableAt (LeviCivita g) 4
    (fun i p => F.field i p) F.volumeForm.mdifferentiableAt
    (fun i => (F.field i).mdifferentiableAt) w
  have hfields (p : M) : (fun i => F.field i p) = F.basis p := (funext (F.basis_apply p)).symm
  have hz (i : Fin 4) : g.inner x (F.field i x) ((LeviCivita g) (F.field i) x w) = 0 := by
    have he := congrArg (fun f : DifferentialForm I M 1 => (f x (fun _ => w) : ℝ)) (F.ω_self i)
    exact he
  simp only [mvfderiv_const, _root_.zero_apply, hfields, Module.Basis.det_self,
    F.volumeForm_apply,basis_det_update,F.repr_eq_inner,hz,Finset.sum_const_zero,sub_zero] at h
  change A b = 0 at h
  change A = 0
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  rw [A.toAlternatingMap.eq_smul_basis_det b]
  change A b • b.det = 0
  rw [h,zero_smul]

end DifferentialGeometry.FourManifold.Chern.OrthonormalFourFrame
