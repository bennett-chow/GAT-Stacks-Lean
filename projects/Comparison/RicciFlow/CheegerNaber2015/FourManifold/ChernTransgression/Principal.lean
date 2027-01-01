/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ChernTransgression.AdaptedEuler
import RicciFlow.CheegerNaber2015.FourManifold.Boundary.ChernDensity

/-! The actual transgression on an outward principal frame gives the positive
Chern boundary polynomial that is estimated on the Cheeger–Naber sublevels. -/
noncomputable section
open Bundle ContinuousAlternatingMap
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.FourManifold.Chern.OrthonormalFourFrame
open DifferentialGeometry.DifferentialForm Geometry.Curvature Geometry.Connection
  Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] {g : SmoothRiemannianMetric I M}
local infixl:70 " ⋏ " => DifferentialForm.wedge

/-- Evaluate on the oriented tangent triple when the first frame vector is the
unit normal with principal derivatives κ. Its normal-direction derivative is unrestricted. -/
theorem boundaryForm_on_principal_frame (F : OrthonormalFourFrame g) (x : M) (κ : Fin 3 → ℝ)
    (hS : ∀ i : Fin 3, covariantAlong g (F.field i.succ) (F.field 0) x = κ i • F.field i.succ x) :
    let t (i : Fin 3) := F.field i.succ x
    F.boundaryForm x t = chernBoundaryPolynomial κ
      (fun i => sectionalCurvature g x (t (i+1)) (t (i+2))) := by
  let t (i : Fin 3) := F.field i.succ x
  have ht (i j : Fin 3) : F.ω i.succ 0 x (fun _ => t j) = if i = j then κ j else 0 := by
    change g.inner x (F.field i.succ x) (covariantAlong g (F.field j.succ) (F.field 0) x) = _
    rw [hS,map_smul,F.orthonormal]
    simp only [smul_eq_mul,Fin.succ_inj]
    split <;> simp
  have hcurv (i j : Fin 3) (hij : i ≠ j) :
      F.Ω i.succ j.succ x ![t i,t j] = sectionalCurvature g x (t i) (t j) := by
    rw [sectionalCurvature_eq_metricRm04StandardAt_of_unit_orthogonal g x (t i) (t j)
      (by simp [t,F.orthonormal])
      (by simp [t,F.orthonormal]) (by simp [t,F.orthonormal,hij])]
    change F.Ω i.succ j.succ x ![F.field i.succ x,F.field j.succ x] = _
    rw [F.curvature_apply,rm04_eq_inner_riem]
  change F.boundaryForm x t = _
  rw [F.boundaryForm_curvature,comm21 (F.ω 1 0 ⋏ F.ω 2 0) (F.ω 3 0)]
  let W (a : DifferentialForm I M 1) (b : DifferentialForm I M 2) :=
    wedgeProduct (a x) (b x) (ContinuousLinearMap.mul ℝ ℝ) t
  change _ * (W _ _ + W _ _ + W _ _ + W _ _ + W _ _) = _
  simp only [W,wedge_one_two]
  have H (i j : Fin 3) :
      (F.ω 1 0 ⋏ F.ω 2 0) x ![t i,t j] =
        (if (0 : Fin 3) = i then κ i else 0) * (if (1 : Fin 3) = j then κ j else 0) -
        (if (0 : Fin 3) = j then κ j else 0) * (if (1 : Fin 3) = i then κ i else 0) := by
    change wedgeProduct (F.ω (0 : Fin 3).succ 0 x) (F.ω (1 : Fin 3).succ 0 x) _ _ = _
    rw [wedge_one_one,ht,ht,ht,ht]
  have h₁ := ht (0 : Fin 3)
  have h₂ := ht (1 : Fin 3)
  have h₃ := ht (2 : Fin 3)
  change (∀ j, F.ω 1 0 x (fun _ => t j) = _) at h₁
  change (∀ j, F.ω 2 0 x (fun _ => t j) = _) at h₂
  change (∀ j, F.ω 3 0 x (fun _ => t j) = _) at h₃
  have K₁ := hcurv 1 2 (by decide)
  have K₂ := hcurv 2 0 (by decide)
  have K₃ := hcurv 0 1 (by decide)
  change F.Ω 2 3 x ![t 1,t 2] = _ at K₁
  change F.Ω 3 1 x ![t 2,t 0] = _ at K₂
  change F.Ω 1 2 x ![t 0,t 1] = _ at K₃
  rw [chernBoundaryPolynomial,Fin.sum_univ_three]
  change _ = (2*κ 0*κ 1*κ 2 +
    (κ 0*sectionalCurvature g x (t 1) (t 2) + κ 1*sectionalCurvature g x (t 2) (t 0) +
      κ 2*sectionalCurvature g x (t 0) (t 1))) / (4*Real.pi^2)
  simp only [h₁,h₂,h₃,H,K₁,K₂,K₃]
  simp (config := { decide := true }) only [ite_true, ite_false, zero_mul, mul_zero,
    add_zero, zero_add, sub_zero, sub_self]
  ring

end DifferentialGeometry.FourManifold.Chern.OrthonormalFourFrame
