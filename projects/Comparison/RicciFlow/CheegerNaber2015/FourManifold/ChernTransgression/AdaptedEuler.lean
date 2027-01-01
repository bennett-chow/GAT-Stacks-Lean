/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ChernTransgression.StructureEquation
import RicciFlow.CheegerNaber2015.FourManifold.ChernTransgression.Cartan

/-! Relative transgression of the genuine Levi-Civita Euler form on an adapted
frame domain in an arbitrary smooth four-dimensional manifold. -/
noncomputable section
open Bundle ContinuousAlternatingMap
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.FourManifold.Chern
open DifferentialGeometry.DifferentialForm Geometry.Curvature Geometry.Connection
  Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]
local notation "d" => DifferentialForm.exteriorDerivative
local infixl:70 " ⋏ " => DifferentialForm.wedge
variable {g : SmoothRiemannianMetric I M}

namespace OrthonormalFourFrame

/-- The distinguished unit section is the zeroth field of the frame. -/
def adapted (F : OrthonormalFourFrame g) : AdaptedConnectionForms I M :=
  ⟨F.ω 1 0, F.ω 2 0, F.ω 3 0, F.ω 2 3, F.ω 3 1, F.ω 1 2⟩

/-- The oriented Chern boundary form as an ordinary smooth three-form on this frame domain. -/
def boundaryForm (F : OrthonormalFourFrame g) : DifferentialForm I M 3 := F.adapted.boundary

private theorem entries (F : OrthonormalFourFrame g) :
    (F.Ω 0 1 = mixed F.adapted.a F.adapted.b F.adapted.c F.adapted.y F.adapted.z) ∧
    (F.Ω 0 2 = mixed F.adapted.b F.adapted.c F.adapted.a F.adapted.z F.adapted.x) ∧
    (F.Ω 0 3 = mixed F.adapted.c F.adapted.a F.adapted.b F.adapted.x F.adapted.y) ∧
    (F.Ω 2 3 = tangential F.adapted.b F.adapted.c F.adapted.x F.adapted.y F.adapted.z) ∧
    (F.Ω 3 1 = tangential F.adapted.c F.adapted.a F.adapted.y F.adapted.z F.adapted.x) ∧
    (F.Ω 1 2 = tangential F.adapted.a F.adapted.b F.adapted.z F.adapted.x F.adapted.y) := by
  simp only [Ω,adapted,mixed,tangential,Fin.sum_univ_four,F.ω_self,F.ω_skew 0 1,
    F.ω_skew 0 2,F.ω_skew 0 3,F.ω_skew 3 2,F.ω_skew 1 3,F.ω_skew 2 1,derivativeNeg,
    negWedge,wedgeNeg,neg_neg,wedgeZero,zeroWedge,add_zero,sub_eq_add_neg]
  exact ⟨by abel,by abel,by abel,by abel,by abel,by abel⟩

theorem adapted_euler (F : OrthonormalFourFrame g) :
    F.adapted.euler = ((2 * Real.pi) ^ 2)⁻¹ •
      (F.Ω 0 1 ⋏ F.Ω 2 3 + F.Ω 0 2 ⋏ F.Ω 3 1 + F.Ω 0 3 ⋏ F.Ω 1 2) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := F.entries
  rw [h₁,h₂,h₃,h₄,h₅,h₆]
  rfl

theorem boundaryForm_curvature (F : OrthonormalFourFrame g) :
    F.boundaryForm = ((2 * Real.pi) ^ 2)⁻¹ •
      (F.ω 1 0 ⋏ F.Ω 2 3 + F.ω 2 0 ⋏ F.Ω 3 1 + F.ω 3 0 ⋏ F.Ω 1 2 +
       (F.ω 1 0 ⋏ F.ω 2 0) ⋏ F.ω 3 0 + (F.ω 1 0 ⋏ F.ω 2 0) ⋏ F.ω 3 0) := by
  obtain ⟨_,_,_,h₄,h₅,h₆⟩ := F.entries
  rw [h₄,h₅,h₆]
  rfl

variable [I.Boundaryless]

private theorem curvature_frame (F : OrthonormalFourFrame g) (x : M) (i j k l : Fin 4) :
    frameTwoForm (F.Ω i j x) (F.basis x) k l = frameCurvature g (F.basis x) j i k l := by
  unfold frameTwoForm frameCurvature
  simp only [F.basis_apply]
  rw [F.curvature_apply]
  exact (curvatureTwoForm_eq_inner g (F.field j x) (F.field i x) ![F.field k x,F.field l x]).symm

/-- The normalized Pfaffian obtained by differentiating the actual connection one-forms
is the intrinsic Euler curvature density times the metric volume form. -/
theorem euler_eq_density (F : OrthonormalFourFrame g) (hdim : Module.finrank ℝ E = 4)
    (x : M) (v : Fin 4 → TangentSpace I x) :
    F.adapted.euler x v = eulerCurvatureDensity g x * (F.basis x).det v := by
  let b := F.basis x
  have hb i j : g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    simpa only [b,F.basis_apply] using F.orthonormal x i j
  have hpf := normalized_frameCurvature_pfaffian hdim g x b hb
  have hF : F.adapted.euler x b = eulerCurvatureDensity g x := by
    have hW (i j k l : Fin 4) : (F.Ω i j ⋏ F.Ω k l) x b =
        wedgeTwoOnFourFrame (frameTwoForm (F.Ω i j x) b) (frameTwoForm (F.Ω k l x) b) :=
      wedge_two_apply_four_frame _ _ b
    rw [F.adapted_euler]
    change ((2 * Real.pi)^2)⁻¹ * ((F.Ω 0 1 ⋏ F.Ω 2 3) x b + (F.Ω 0 2 ⋏ F.Ω 3 1) x b +
      (F.Ω 0 3 ⋏ F.Ω 1 2) x b) = _
    rw [hW,hW,hW]
    rw [← hpf,div_eq_inv_mul]
    congr 1
    unfold curvaturePfaffianOnFrame wedgeTwoOnFourFrame
    simp only [b,F.curvature_frame]
    have hs (i j k l : Fin 4) : frameCurvature g (F.basis x) i j k l =
        -frameCurvature g (F.basis x) j i k l :=
      (mem_algebraicCurvatureTensorSubmodule_iff_symmetries.mp
        (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)).1 ..
    simp only [hs 1 0, hs 2 0, hs 3 0, hs 3 2, hs 2 1]
    ring
  have he := (F.adapted.euler x).toAlternatingMap.eq_smul_basis_det b
  exact (DFunLike.congr_fun he v).trans (by
    change F.adapted.euler x b * b.det v = _
    rw [hF])

/-- On every smooth orthonormal frame domain, the Euler transgression has exterior
derivative minus the actual four-dimensional curvature density. -/
theorem exteriorDerivative_boundaryForm (F : OrthonormalFourFrame g)
    (hdim : Module.finrank ℝ E = 4) (x : M) (v : Fin 4 → TangentSpace I x) :
    d F.boundaryForm x v = -(eulerCurvatureDensity g x * (F.basis x).det v) := by
  change d F.adapted.boundary x v = _
  rw [F.adapted.exteriorDerivative_boundary]
  change (-1 : ℝ) * F.adapted.euler x v = _
  rw [F.euler_eq_density hdim,neg_one_mul]

end OrthonormalFourFrame
end DifferentialGeometry.FourManifold.Chern
