/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/


import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.PolarMetricLimit
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.CylinderEstimate
import DifferentialGeometry.Geometry.Metric.PolarCoordinates

/-! # Log-polar diffeomorphism of the punctured blow-down chart

The axial cylinder coordinate is the logarithm of Euclidean radius, so
the cylinder's unit axial field maps to the Euler vector field on the
punctured space.
-/

noncomputable section
open Set Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open BryantBlueprint
namespace BryantLaw
private local instance : Fact (Module.finrank ℝ LinkAmbient = 3 + 1) := ⟨by simp [LinkAmbient]⟩
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
local notation "Cyl" => RoundLink × ℝ

/-- The intrinsic smooth domain of the limiting log-polar chart. -/
def puncturedBlowdown : Opens (Euc 4) := ⟨{0}ᶜ, isOpen_compl_singleton⟩

private def expRadius (q : Cyl) : Cyl := (q.1, Real.exp q.2)

private theorem smooth_expRadius : ContMDiff P P ∞ expRadius :=
  contMDiff_fst.prodMk ((Real.contDiff_exp.contMDiff).comp contMDiff_snd)

private theorem expRadius_source (q : Cyl) :
    expRadius q ∈ (euclideanPolarDiffeomorph (E := LinkAmbient) (n := 3)).source :=
  Real.exp_pos _

/-- The full product-to-punctured-space identification, with inverse
`y ↦ (y / ‖y‖, log ‖y‖)`. -/
def logPolarCylinderDiffeomorph : Cyl ≃ₘ⟮P,I₄⟯ puncturedBlowdown := by
  let e := euclideanPolarDiffeomorph (E := LinkAmbient) (n := 3)
  let F (q : Cyl) : puncturedBlowdown := ⟨e (expRadius q), e.map_source (expRadius_source q)⟩
  let G (y : puncturedBlowdown) : Cyl := ((e.symm y).1, Real.log (e.symm y).2)
  refine
    { toFun := F
      invFun := G
      left_inv := ?_
      right_inv := ?_
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_ }
  · intro q
    change ((e.symm (e (expRadius q))).1, Real.log (e.symm (e (expRadius q))).2) = q
    have hl : e.symm (e (expRadius q)) = expRadius q := e.left_inv (expRadius_source q)
    rw [hl]
    simp [expRadius]
  · intro y
    apply Subtype.ext
    change e (expRadius (G y)) = (y : Euc 4)
    have hy : (y : Euc 4) ∈ e.target := y.property
    have hpos : 0 < (e.symm (y : Euc 4)).2 := e.map_target hy
    have he : expRadius (G y) = e.symm (y : Euc 4) := by
      change ((e.symm (y : Euc 4)).1, Real.exp (Real.log (e.symm (y : Euc 4)).2)) = _
      rw [Real.exp_log hpos]
    rw [he]
    exact e.right_inv hy
  · apply (ContMDiff.subtypeVal_comp_iff puncturedBlowdown F).mp
    exact euclideanPolarMap_smooth.comp smooth_expRadius
  · intro y
    have hy : (y : Euc 4) ∈ e.target := y.property
    have h := contMDiffAt_subtype_iff.mpr (e.symm.contMDiffOn.contMDiffAt
      (e.open_target.mem_nhds hy))
    have hpos : 0 < (e.symm (y : Euc 4)).2 := e.map_target hy
    exact (contMDiffAt_fst.comp y h).prodMk
      ((Real.contDiffAt_log.mpr hpos.ne').contMDiffAt.comp y (contMDiffAt_snd.comp y h))

theorem logPolarCylinderDiffeomorph_apply (q : Cyl) :
    (logPolarCylinderDiffeomorph q : Euc 4) = Real.exp q.2 • (q.1 : Euc 4) := rfl

theorem logPolarCylinderDiffeomorph_inv (y : puncturedBlowdown) :
    ((logPolarCylinderDiffeomorph.symm y).1 : Euc 4) = ‖(y : Euc 4)‖⁻¹ • (y : Euc 4) ∧
      (logPolarCylinderDiffeomorph.symm y).2 = Real.log ‖(y : Euc 4)‖ :=
  ⟨euclideanPolarDiffeomorph_symm_fst_val y.property,
    congrArg Real.log (euclideanPolarDiffeomorph_symm_snd y.property)⟩

private theorem expRadius_deriv (q : Cyl) (v : TangentSpace P q) :
    mfderiv P P expRadius q v = (v.1, Real.exp q.2 * v.2) := by
  have he := (Real.hasDerivAt_exp q.2).hasFDerivAt.hasMFDerivAt_model.comp q
    (hasMFDerivAt_snd (I := 𝓡 3) (I' := 𝓘(ℝ)) q)
  have h := (hasMFDerivAt_fst (I := 𝓡 3) (I' := 𝓘(ℝ)) q).prodMk he
  have hh := congrArg (fun d : TangentSpace P q →L[ℝ] TangentSpace P (expRadius q) => d v) h.mfderiv
  apply hh.trans
  change (v.1, v.2 * Real.exp q.2) = (v.1, Real.exp q.2 * v.2)
  rw [mul_comm]

set_option backward.isDefEq.respectTransparency false in
/-- Full differential, with the sphere derivative expressed by its actual
tangent inclusion into Euclidean space. -/
theorem logPolarCylinderDiffeomorph_deriv (q : Cyl) (v : TangentSpace P q) :
    mfderiv P I₄ logPolarCylinderDiffeomorph q v =
      (Real.exp q.2 * v.2) • (q.1 : Euc 4) + Real.exp q.2 • dIncl (n := 3) q.1 v.1 := by
  let F := logPolarCylinderDiffeomorph
  have hd := mfderiv_comp (I := P) (I' := I₄) (I'' := I₄) q
    (contMDiff_subtype_val (U := puncturedBlowdown) (n := ∞) |>.contMDiffAt.mdifferentiableAt
      (by simp)) (F.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
  have he := mfderiv_comp (I := P) (I' := P) (I'' := I₄) q
    ((euclideanPolarMap_smooth (n := 3)).contMDiffAt.mdifferentiableAt (by simp))
    (smooth_expRadius.contMDiffAt.mdifferentiableAt (by simp))
  have hz := euclideanPolarMap_mfderiv (n := 3) (expRadius q)
    (mfderiv P P expRadius q v)
  rw [expRadius_deriv] at hz
  have hf : (Subtype.val : puncturedBlowdown → Euc 4) ∘ F =
      euclideanPolarMap ∘ expRadius := rfl
  rw [hf, he] at hd
  have hz' := congrArg (fun d => (d : TangentSpace P q →L[ℝ] Euc 4) v) hd
  rw [mfderiv_subtype_val] at hz'
  apply hz'.symm.trans
  change mfderiv P I₄ euclideanPolarMap (expRadius q) (mfderiv P P expRadius q v) = _
  rw [expRadius_deriv]
  exact hz

end BryantLaw
