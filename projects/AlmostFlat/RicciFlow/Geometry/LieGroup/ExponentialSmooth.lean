/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.OneParameterSmooth
import DifferentialGeometry.Bundle.TangentSpace

/-! # Smooth dependence of the Lie-group exponential

The initial velocity is frozen as a second component of a vector field on the
product of the group and its Lie algebra. Global integral curves of this actual
smooth field are supplied by `OneParameter`. Smoothness of its global flow gives
joint smoothness in velocity and time, and hence smoothness of the exponential.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Function Manifold DifferentialGeometry DifferentialGeometry.Analysis.ODE
open scoped Manifold ContDiff

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- Left-invariant fields depend smoothly on both the base point and their
initial tangent vector. -/
theorem contMDiff_mulInvariantVectorField_joint :
    ContMDiff (I.prod 𝓘(ℝ, E)) I.tangent ∞
      (fun p : G × E => (⟨p.1, mulInvariantVectorField (I := I) p.2 p.1⟩ : TangentBundle I G)) := by
  let f₁ : G × E → TangentBundle I G := fun p => ⟨p.1, 0⟩
  let f₂ : G × E → TangentBundle I G := fun p => ⟨1, p.2⟩
  have h₁ : ContMDiff (I.prod 𝓘(ℝ, E)) I.tangent ∞ f₁ :=
    (contMDiff_zeroSection ℝ (TangentSpace I)).comp contMDiff_fst
  have h₂ : ContMDiff (I.prod 𝓘(ℝ, E)) I.tangent ∞ f₂ :=
    (contMDiff_tangentFiber (I := I) (1 : G)).comp contMDiff_snd
  have hmul := (contMDiff_mul (G := G) I ∞).contMDiff_tangentMap (show ∞ + 1 ≤ ∞ by simp)
  have h := (hmul.comp contMDiff_equivTangentBundleProd_symm).comp (h₁.prodMk h₂)
  convert! h with p
  · simp [f₁, f₂]
  · simp only [comp_apply, tangentMap, f₁, f₂]
    rw [mfderiv_prod_eq_add_apply ((contMDiff_mul (G := G) I ∞).mdifferentiableAt (by simp))]
    change mulInvariantVectorField (I := I) p.2 p.1 =
      mfderiv I I (fun g : G => g * 1) p.1 0 +
        mfderiv I I (fun g : G => p.1 * g) 1 p.2
    simp only [map_zero, zero_add, mulInvariantVectorField]

/-- The invariant field with its initial velocity retained as a constant parameter. -/
def parameterizedInvariantField (p : G × E) : TangentSpace (I.prod 𝓘(ℝ, E)) p :=
  (mulInvariantVectorField (I := I) p.2 p.1, 0)

theorem contMDiff_parameterizedInvariantField :
    ContMDiff (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E)).tangent ∞
      (fun p : G × E => (⟨p, parameterizedInvariantField (I := I) p⟩ :
        TangentBundle (I.prod 𝓘(ℝ, E)) (G × E))) := by
  have h₁ := contMDiff_mulInvariantVectorField_joint (I := I) (G := G)
  have h₂ : ContMDiff (I.prod 𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞
      (fun p : G × E => (⟨p.2, 0⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, E))).comp contMDiff_snd
  exact contMDiff_equivTangentBundleProd_symm.comp (h₁.prodMk h₂)

variable [CompleteSpace E] [T2Space G] [I.Boundaryless]

set_option backward.isDefEq.respectTransparency false in
/-- Explicit global integral curves of the augmented field. -/
theorem isMIntegralCurve_parameterizedInvariantField (g : G) (v : E) :
    IsMIntegralCurve (fun t => (g * oneParameterCurve (I := I) v t, v))
      (parameterizedInvariantField (I := I)) := by
  have hγ := isMIntegralCurve_mul_left (isMIntegralCurve_oneParameterCurve (I := I) v) g
  intro t
  apply ((hγ t).prodMk (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ))
    (I' := 𝓘(ℝ, E)) v t)).congr_mfderiv
  apply ContinuousLinearMap.ext
  intro r
  change ((show ℝ from r) • mulInvariantVectorField (I := I) v (g * oneParameterCurve v t), 0) =
    ((show ℝ from r) • mulInvariantVectorField (I := I) v (g * oneParameterCurve v t),
      (show ℝ from r) • (0 : E))
  simp only [smul_zero]

private theorem parameterizedInvariantField_complete (p : G × E) :
    ∃ γ : ℝ → G × E, γ 0 = p ∧
      IsMIntegralCurve γ (parameterizedInvariantField (I := I)) :=
  ⟨fun t => (p.1 * oneParameterCurve (I := I) p.2 t, p.2), by simp,
    isMIntegralCurve_parameterizedInvariantField p.1 p.2⟩

variable [FiniteDimensional ℝ E]

/-- Global smooth dependence on both initial velocity and real time. -/
theorem contMDiff_oneParameterCurve_joint :
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) I ∞
      (fun p : E × ℝ => oneParameterCurve (I := I) (G := G) p.1 p.2) := by
  let V := parameterizedInvariantField (I := I) (G := G)
  let hc := parameterizedInvariantField_complete (I := I) (G := G)
  have hs := contMDiff_curveAt V contMDiff_parameterizedInvariantField hc
  have heq (v : E) :
      curveAt V hc (1, v) = (fun t => (oneParameterCurve (I := I) v t, v)) := by
    apply isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
      (contMDiff_parameterizedInvariantField.of_le (by simp))
      (curveAt_integralCurve V hc (1, v))
    · simpa using isMIntegralCurve_parameterizedInvariantField (I := I) (1 : G) v
    · simp [curveAt_zero]
  have hp : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, E))) ∞
      (fun p : E × ℝ => (p.2, ((1 : G), p.1))) :=
    contMDiff_snd.prodMk (contMDiff_const.prodMk contMDiff_fst)
  have h := contMDiff_fst.comp (hs.comp hp)
  simpa only [Function.comp_def, heq] using h

/-- The time-one exponential of a finite-dimensional smooth Lie group is smooth. -/
theorem contMDiff_exp : ContMDiff 𝓘(ℝ, E) I ∞ (fun v : E => exp (I := I) (G := G) v) := by
  have hp : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞
      (fun v : E => (v, (1 : ℝ))) := contMDiff_id.prodMk contMDiff_const
  simpa only [exp, Function.comp_def] using
    (contMDiff_oneParameterCurve_joint (I := I) (G := G)).comp hp

end LieGroup
