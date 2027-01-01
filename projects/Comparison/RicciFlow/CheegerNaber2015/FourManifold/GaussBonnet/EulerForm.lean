/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.GaussBonnet.Exterior
import RicciFlow.CheegerNaber2015.FourManifold.GaussBonnet.Orthonormal

/-! The Levi-Civita curvature two-forms and their normalized Pfaffian as a
continuous alternating four-form on the tangent space. -/
noncomputable section
open Bundle ContinuousAlternatingMap
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.FourManifold
open Geometry.Curvature Geometry.Connection Geometry.Riemannian Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]

omit [I.Boundaryless] [T2Space M] [BoundarylessManifold I M] in
private theorem curvature_curry_two_apply (g : SmoothRiemannianMetric I M) {x : M}
    (u v : TangentSpace I x) (z : Fin 2 → TangentSpace I x) :
    (((metricRm04At g x).curryLeft u).curryLeft v) z =
      metricRm04StandardAt g x u v (z 0) (z 1) := by
  simp only [ContinuousMultilinearMap.curryLeft_apply, metricRm04StandardAt,
    tensor04StandardAt]
  apply congrArg (fun w : Fin 4 → TangentSpace I x => metricRm04At g x w)
  funext a
  fin_cases a <;> rfl

/-- Curvature form in the two frame directions `u,v`. Its value on `a,b` is
`⟨Rm(a,b)u,v⟩` by the Riemann tensor's pair symmetry. -/
def curvatureTwoForm (g : SmoothRiemannianMetric I M) {x : M} (u v : TangentSpace I x) :
    TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ where
  toContinuousMultilinearMap := ((metricRm04At g x).curryLeft u).curryLeft v
  map_eq_zero_of_eq' z i j he hij := by
    have he' : z 0 = z 1 := by
      fin_cases i <;> fin_cases j <;> first | exact he | exact he.symm | exact (hij rfl).elim
    change (((metricRm04At g x).curryLeft u).curryLeft v) z = 0
    rw [curvature_curry_two_apply, he']
    have hh := (mem_algebraicCurvatureTensorSubmodule_iff_symmetries.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)).2.1 u v (z 1) (z 1)
    change metricRm04StandardAt g x u v (z 1) (z 1) =
      -metricRm04StandardAt g x u v (z 1) (z 1) at hh
    linarith

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem curvatureTwoForm_apply (g : SmoothRiemannianMetric I M) {x : M}
    (u v : TangentSpace I x) (z : Fin 2 → TangentSpace I x) :
    curvatureTwoForm g u v z = metricRm04StandardAt g x u v (z 0) (z 1) :=
  curvature_curry_two_apply g u v z

theorem curvatureTwoForm_eq_inner (g : SmoothRiemannianMetric I M) {x : M}
    (u v : TangentSpace I x) (z : Fin 2 → TangentSpace I x) :
    curvatureTwoForm g u v z =
      g.inner x v (riemannOp (cov := LeviCivita (I := I) g) x (z 0) (z 1) u) := by
  rw [curvatureTwoForm_apply]
  exact (tensor04StandardAt_pair_swap_of_mem_algebraicCurvatureTensorSubmodule
    (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x) ..).trans
    (rm04_eq_inner_riem g x (z 0) (z 1) u v)

/-- Euler form of the Levi-Civita connection in the chosen orthonormal frame,
using the ordinary exterior products and the universal Chern–Weil normalization. -/
def frameEulerForm (g : SmoothRiemannianMetric I M) {x : M} (b : Fin 4 → TangentSpace I x) :
    TangentSpace I x [⋀^Fin 4]→L[ℝ] ℝ :=
  let Ω := fun i j : Fin 4 => curvatureTwoForm g (b i) (b j)
  let W := fun i j k l => wedgeProduct (Ω i j) (Ω k l) (ContinuousLinearMap.mul ℝ ℝ)
  ((2 * Real.pi) ^ 2)⁻¹ • (W 0 1 2 3 - W 0 2 1 3 + W 0 3 1 2)

theorem frameEulerForm_on_orthonormal_basis (hdim : Module.finrank ℝ E = 4)
    (g : SmoothRiemannianMetric I M) {x : M} (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    frameEulerForm g b b = eulerCurvatureDensity g x := by
  have h (i j : Fin 4) : frameTwoForm (curvatureTwoForm g (b i) (b j)) b = frameCurvature g b i j :=
    funext₂ fun _ _ => curvatureTwoForm_apply g _ _ _
  unfold frameEulerForm
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.sub_apply, wedge_two_apply_four_frame, h, smul_eq_mul]
  rw [← normalized_frameCurvature_pfaffian hdim g x b hb, div_eq_inv_mul]
  rfl

/-- On every tuple of tangent vectors, the genuine curvature Euler form is the
intrinsic Euler density times the oriented metric volume form in this frame. -/
theorem frameEulerForm_eq_density_mul_det (hdim : Module.finrank ℝ E = 4)
    (g : SmoothRiemannianMetric I M) {x : M} (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin 4 → TangentSpace I x) :
    frameEulerForm g b v = eulerCurvatureDensity g x * b.det v := by
  have h := (frameEulerForm g b).toAlternatingMap.eq_smul_basis_det b
  exact (DFunLike.congr_fun h v).trans (by
    change frameEulerForm g b b * b.det v = _
    rw [frameEulerForm_on_orthonormal_basis hdim g b hb])

end DifferentialGeometry.FourManifold
