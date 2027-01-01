/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.UnmarkedChartSoliton
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.CylinderCurvature
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Descent
import DifferentialGeometry.Geometry.Connection.Cylinder

/-! # Product-coordinate identities of a genuine round cylinder patch -/

open Manifold Set Filter
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
noncomputable section
namespace BryantBlueprint.SphericalEnd

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "V" => E₃ × ℝ
local notation "J" => 𝓘(ℝ, V)
local notation "J₃" => 𝓡 3
local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
local notation "S" => BryantLaw.RoundLink
private local instance : Fact (Module.finrank ℝ BryantLaw.LinkAmbient = 3 + 1) := ⟨by simp⟩

/-- The product of an angular chart with the unchanged axial coordinate. -/
def roundPatch (e : E₃ → S) (z : V) : S × ℝ := (e z.1, z.2)

theorem roundPatch_local (e : E₃ → S) (he : IsLocalDiffeomorph J₃ J₃ ∞ e) :
    IsLocalDiffeomorph J P ∞ (roundPatch e) := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.isLocalDiffeomorph_prod_real e he

private theorem roundPatch_deriv (e : E₃ → S) (he : IsLocalDiffeomorph J₃ J₃ ∞ e)
    (x v : V) : mfderiv J P (roundPatch e) x v = (mfderiv J₃ J₃ e x.1 v.1, v.2) := by
  change (mfderiv J P (fun z : V => ((e ∘ Prod.fst) z, Prod.snd z)) x) v = _
  have hf : MDifferentiableAt J J₃ (@Prod.fst E₃ ℝ) x := differentiableAt_fst.mdifferentiableAt
  have hs : MDifferentiableAt J 𝓘(ℝ) (@Prod.snd E₃ ℝ) x := differentiableAt_snd.mdifferentiableAt
  rw [mfderiv_prodMk (he.contMDiff.mdifferentiableAt (by simp) |>.comp x hf) hs]
  rw [mfderiv_comp x (he.contMDiff.mdifferentiableAt (by simp)) hf]
  simp only [mfderiv_eq_fderiv, fderiv_fst, fderiv_snd]
  rfl

/-- Metric induced by any angular coordinates on the actual shrinking-cylinder slice. -/
def roundPatchMetric (a : ℝ) (ha : 0 < a) (e : E₃ → S) (he : IsLocalDiffeomorph J₃ J₃ ∞ e) :
    SmoothRiemannianMetric J V :=
  localPullMetric (cylinderMetric (scaleMetric a ha BryantLaw.roundLinkMetric))
    (roundPatch e) (roundPatch_local e he)

/-- The axis has length one and vanishing Hessian. The Ricci kernel consists
exactly of axial vectors in every such angular chart. -/
theorem roundPatch_axis (a : ℝ) (ha : 0 < a) (e : E₃ → S) (he : IsLocalDiffeomorph J₃ J₃ ∞ e)
    (x : V) :
    let G := roundPatchMetric a ha e he
    (∀ t : ℝ, coordinateInner G x (0, t) = t • ContinuousLinearMap.snd ℝ E₃ ℝ) ∧
      (∀ w : V, coordinateRicci G x w = 0 → w.1 = 0) ∧
      ∀ v w, hessFun G Prod.snd x v w = 0 := by
  let g := scaleMetric a ha BryantLaw.roundLinkMetric
  let χ := roundPatch e
  let hχ := roundPatch_local e he
  let G := localPullMetric (cylinderMetric g) χ hχ
  have D (w : V) := roundPatch_deriv e he x w
  have hz : mfderiv J₃ J₃ e x.1 (0 : E₃) = (0 : TangentSpace J₃ (e x.1)) :=
    (mfderiv J₃ J₃ e x.1).map_zero
  constructor
  · intro t
    apply ContinuousLinearMap.ext
    intro w
    change G.inner x (0, t) w = t * w.2
    erw [localPullMetric_inner (cylinderMetric g) χ hχ x (0,t) w,
      cylinderMetric_inner g (χ x), D (0, t), D w]
    change g.inner (e x.1) ((mfderiv J₃ J₃ e x.1) (0 : E₃)) _ + t * w.2 = t * w.2
    rw [hz]
    simp
  constructor
  · intro w hw
    have h := congrArg (fun (L : V →L[ℝ] ℝ) => L w) hw
    change ricciTensor G x w w = 0 at h
    erw [ricciTensor_localPull (cylinderMetric g) χ hχ x w w,
      BryantLaw.ricci_shrinking_cylinder ha (χ x), D w] at h
    apply (he.mfderivToContinuousLinearEquiv (by simp) x.1).injective
    change mfderiv J₃ J₃ e x.1 w.1 = _
    change mfderiv J₃ J₃ e x.1 w.1 = mfderiv J₃ J₃ e x.1 (0 : E₃)
    rw [hz]
    by_contra hne
    have hp := BryantLaw.roundLinkMetric.pos (e x.1) (mfderiv J₃ J₃ e x.1 w.1) hne
    dsimp only [roundPatch, χ] at h
    exact (mul_pos (show (0 : ℝ) < 2 by norm_num) hp).ne' h
  · intro v w
    let z : C^∞⟮P, S × ℝ; ℝ⟯ := ⟨Prod.snd, contMDiff_snd⟩
    change hessFun G (z ∘ χ) x v w = 0
    rw [hessFun_localPull]
    exact hessFun_height_cylinderMetric g _ _ _

end BryantBlueprint.SphericalEnd
