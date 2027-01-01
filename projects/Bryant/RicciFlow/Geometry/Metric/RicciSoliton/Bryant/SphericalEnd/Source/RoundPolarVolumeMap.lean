/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSliceVolumeNormalization
import DifferentialGeometry.Geometry.Metric.Cylinder.TangentFraming
import DifferentialGeometry.Geometry.Metric.PolarCoordinates
import DifferentialGeometry.Topology.Manifold.OpenEmbedding
import DifferentialGeometry.Analysis.Integration.Measure.Conformal

/-! # The Euclidean volume of the conformal cylinder in logarithmic polar coordinates -/
noncomputable section
open Set Metric MeasureTheory DifferentialGeometry Manifold Function
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure
open scoped Manifold ENNReal ContDiff NNReal InnerProductSpace
namespace BryantBlueprint.SphericalEnd
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
private abbrev Ic := (𝓡 3).prod 𝓘(ℝ,ℝ)
local notation "I₄" => 𝓘(ℝ,Euc 4)

/-- The round cylinder with unit spherical radius. -/
def unitRoundCylinder := Metric.cylinderMetric (roundMetric (E := Euc 4) (n := 3))

def roundLogRadius : C^∞⟮Ic, RoundCylinder; ℝ⟯ := ⟨Prod.snd,contMDiff_snd⟩

/-- Logarithmic polar coordinates on punctured Euclidean four-space. -/
def roundPolarMap (x : RoundCylinder) : Euc 4 := Real.exp x.2 • (x.1 : Euc 4)

theorem roundPolarMap_smooth : ContMDiff Ic I₄ ∞ roundPolarMap :=
  (Real.contDiff_exp.contMDiff.comp contMDiff_snd).smul
    ((contMDiff_coe_sphere (n := 3)).comp contMDiff_fst)

theorem roundPolarMap_mfderiv (x : RoundCylinder) (v : TangentSpace Ic x) :
    mfderiv Ic I₄ roundPolarMap x v =
      Real.exp x.2 • (dIncl (n := 3) x.1 v.1 + v.2 • (x.1 : Euc 4)) := by
  let T := Prod.map (id : RoundLink → RoundLink) Real.exp
  have he : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ Real.exp := Real.contDiff_exp.contMDiff
  have hT : ContMDiff Ic Ic ∞ T := contMDiff_id.prodMap he
  change mfderiv Ic I₄ (euclideanPolarMap ∘ T) x v = _
  rw [mfderiv_comp x ((euclideanPolarMap_smooth (n := 3)).mdifferentiableAt (by simp))
    (hT.mdifferentiableAt (by simp))]
  simp only [ContinuousLinearMap.comp_apply,euclideanPolarMap_mfderiv]
  dsimp only [T]
  rw [mfderiv_prodMap mdifferentiableAt_id (he.mdifferentiableAt (by simp)),mfderiv_id,
    mfderiv_eq_fderiv,(Real.hasDerivAt_exp _).hasFDerivAt.fderiv]
  change (v.2 * Real.exp x.2) • (x.1 : Euc 4) + Real.exp x.2 • dIncl (n := 3) x.1 v.1 = _
  simp only [smul_add,smul_smul,mul_comm (Real.exp x.2),add_comm]

theorem roundPolarMap_injective : Injective roundPolarMap := by
  intro x y he
  have h : (x.1,Real.exp x.2) = (y.1,Real.exp y.2) :=
    euclideanPolarMap_injOn (E := Euc 4) (x₁ := (x.1,Real.exp x.2))
      (x₂ := (y.1,Real.exp y.2)) (Real.exp_pos _) (Real.exp_pos _) he
  have h₁ := (Prod.mk.inj h).1
  have h₂ := (Prod.mk.inj h).2
  exact Prod.ext h₁ (Real.exp_injective h₂)

theorem roundPolarMap_localDiffeomorph : IsLocalDiffeomorph Ic I₄ ∞ roundPolarMap := by
  apply DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv
    roundPolarMap roundPolarMap_smooth _ (by simp [Module.finrank_prod,Euc])
  intro x v w he
  rw [roundPolarMap_mfderiv,roundPolarMap_mfderiv] at he
  have hi := (smul_right_injective (Euc 4) (Real.exp_ne_zero x.2)) he
  exact (cylinderTangentFraming (n := 3) x).injective hi

theorem roundPolarMap_conformal (x : RoundCylinder) (v w : TangentSpace Ic x) :
    (conformalMetric unitRoundCylinder roundLogRadius).inner x v w =
      (euclideanMetric (E := Euc 4)).inner (roundPolarMap x)
        (mfderiv Ic I₄ roundPolarMap x v) (mfderiv Ic I₄ roundPolarMap x w) := by
  have ho (a : TangentSpace (𝓡 3) x.1) : inner ℝ (x.1 : Euc 4) (dIncl (n := 3) x.1 a) = 0 := by
    rw [← dInclEquiv_coe (n := 3) x.1]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp ((dInclEquiv (n := 3) x.1 a).2)
  have ho' (a : TangentSpace (𝓡 3) x.1) : inner ℝ (dIncl (n := 3) x.1 a) (x.1 : Euc 4) = 0 :=
    (real_inner_comm _ _).trans (ho a)
  rw [conformalMetric_inner,euclideanMetric_inner,roundPolarMap_mfderiv,roundPolarMap_mfderiv]
  change Real.exp (2*x.2) * (unitRoundCylinder.inner x v w) =
    inner ℝ (Real.exp x.2 • (dIncl (n := 3) x.1 v.1 + v.2 • (x.1 : Euc 4)) : Euc 4)
      (Real.exp x.2 • (dIncl (n := 3) x.1 w.1 + w.2 • (x.1 : Euc 4)))
  rw [show 2*x.2 = x.2+x.2 by ring,Real.exp_add]
  have hround : unitRoundCylinder.inner x v w =
      inner ℝ (dIncl (n := 3) x.1 v.1) (dIncl (n := 3) x.1 w.1) + v.2*w.2 := by
    rw [unitRoundCylinder,Metric.cylinderMetric_inner]
    rfl
  rw [hround]
  simp only [real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_add_right,
    real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow]
  rw [ho w.1,ho' v.1]
  ring

end BryantBlueprint.SphericalEnd
