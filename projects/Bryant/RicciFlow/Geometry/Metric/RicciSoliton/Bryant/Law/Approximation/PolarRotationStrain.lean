/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.RotationJets
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.MovingTensorForm
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.PolarGramModel
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Naturality of the actual rotation strain under the parabolic polar charts -/

noncomputable section
open Manifold Filter Metric Set Topology
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open BryantBlueprint BryantLaw
namespace BryantBlueprint.NormalEndChart
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)
local notation "Vec" => Cₛ^∞⟮I₄; E₄, (TangentSpace I₄ : M → Type _)⟯
local notation "Two" => Tensor0SField (I := I₄) (M := M) ∞ 2

/-- A Euclidean rotation is unchanged by all the radial reparametrizations. -/
theorem logPolarMap_rotation (R t : ℝ) (A : E₄ →L[ℝ] E₄) (hA : ∀ y, ⟪y, A y⟫_ℝ = 0)
    {y : E₄} (hy : y ≠ 0) :
    fderiv ℝ (logPolarMap R t) y (A y) = A (logPolarMap R t y) := by
  have hy₀ := norm_pos_iff.mpr hy
  have ho : ⟪BryantBlueprint.radialDirection y, A y⟫_ℝ = 0 := by
    rw [BryantBlueprint.radialDirection,real_inner_smul_left,hA,mul_zero]
  rw [logPolarMap_derivative R t hy₀,ho,mul_zero,zero_smul,add_zero,angularPart,ho,zero_smul,
    sub_zero,logPolarMap_eq,BryantBlueprint.radialDirection,A.map_smul,A.map_smul,smul_smul,
    div_eq_mul_inv]

private theorem rotation_second_derivative {F : E₄ → E₄} {y : E₄} (hF : ContDiffAt ℝ ∞ F y)
    (A : E₄ →L[ℝ] E₄) (h : (fun z => fderiv ℝ F z (A z)) =ᶠ[𝓝 y] fun z => A (F z))
    (w : E₄) : fderiv ℝ (fderiv ℝ F) y (A y) w + fderiv ℝ F y (A w) = A (fderiv ℝ F y w) := by
  have hd := (hF.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hn := (hd.hasFDerivAt.clm_apply A.hasFDerivAt).congr_of_eventuallyEq h.symm
  have hcomp := A.hasFDerivAt.comp y ((hF.differentiableAt (by simp)).hasFDerivAt)
  have he := congrArg (fun B : E₄ →L[ℝ] E₄ => B w) (hn.unique hcomp)
  rw [hF.isSymmSndFDerivAt (by simp) (A y) w]
  change _ + _ = _
  simpa only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    add_comm] using he

/-- Testing against two arbitrary fixed slots gives the ordinary pullback of the raw
Cartesian strain. The second derivatives of the polar map cancel by rotation equivariance. -/
theorem polarGramModel_rotation {R t : ℝ} (hR : 0 < R) (A : E₄ →L[ℝ] E₄) (hA : ∀ y, ⟪y, A y⟫_ℝ = 0)
    {y : E₄} (hy : y ≠ 0) (hs : C.start < movingHeight R t (Real.log ‖y‖)) (v w : E₄) :
    let F := logPolarMap R t
    let L := fderiv ℝ F y
    rotationStrainForm (polarGramModel C R t) y A v w =
      R⁻¹ * rotationStrainForm C.gram (F y) A (L v) (L w) := by
  let F := logPolarMap R t
  let L := fderiv ℝ F
  let G := C.gram
  have hF := logPolarMap_contDiffAt R t hy
  have hFd := (hF.differentiableAt (by simp)).hasFDerivAt
  have hL := (hF.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hx := (mem_normalMovingChart C hR hy hs).2
  have hG := C.gram_smooth.contDiffAt (C.chart.open_source.mem_nhds hx)
  have hGd := (hG.differentiableAt (by simp)).hasFDerivAt
  have hP (u) := hL.hasFDerivAt.clm_apply (hasFDerivAt_const u y)
  have hi := ((((hGd.comp y hFd).clm_apply (hP v)).clm_apply (hP w)).const_smul R⁻¹)
  have hg := polarGramModel_smoothAt C hR hy hs
  have h := (((hg.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const v y)).clm_apply (hasFDerivAt_const w y))
  have hfun : (fun z => polarGramModel C R t z v w) =
      fun z => R⁻¹ • C.gram (F z) (L z v) (L z w) := rfl
  rw [hfun] at h
  have dh := congrArg (fun B : E₄ →L[ℝ] ℝ => B (A y)) (h.unique hi)
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    zero_apply,map_zero,zero_add,smul_apply,smul_eq_mul] at dh
  have equiv : (fun z => fderiv ℝ F z (A z)) =ᶠ[𝓝 y] fun z => A (F z) := by
    filter_upwards [isOpen_ne.mem_nhds hy] with z hz
    exact logPolarMap_rotation R t A hA hz
  have hv := rotation_second_derivative (F := F) hF A equiv v
  have hw := rotation_second_derivative (F := F) hF A equiv w
  dsimp only
  simp only [rotationStrainForm_apply,dh,polarGramModel_apply]
  change R⁻¹*(G (F y) (L y v) (fderiv ℝ L y (A y) w) +
    (G (F y) (fderiv ℝ L y (A y) v) (L y w) + fderiv ℝ G (F y) (L y (A y)) (L y v) (L y w))) +
    (G (F y) (L y (A v)) (L y w)/R + G (F y) (L y v) (L y (A w))/R) = _
  rw [show L y (A y) = A (F y) from logPolarMap_rotation R t A hA hy,← hv,← hw]
  simp only [map_add,add_apply,div_eq_mul_inv]
  ring

end BryantBlueprint.NormalEndChart
