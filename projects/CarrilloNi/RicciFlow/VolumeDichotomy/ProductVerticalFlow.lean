/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CommonParallelProductFamily
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! # Actual product vertical curves are the complete normal flow -/
noncomputable section
open Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.ODE
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [I.Boundaryless]
  [T2Space M] [IsManifold J ∞ N] [T2Space N] in
/-- The exact differential of an actual product map supplies its vertical
integral curves; no flow-coordinate law is assumed. -/
theorem product_vertical_isMIntegralCurve
    (Φ : (N × ℝ) ≃ₘ⟮J.prod 𝓘(ℝ, ℝ), I⟯ M)
    (X : Cₛ^∞⟮I; E, TangentSpace I⟯)
    (hvertical : ∀ n t r, mfderiv (J.prod 𝓘(ℝ, ℝ)) I Φ (n, t) (0, r) =
      r • X (Φ (n, t))) (n : N) :
    IsMIntegralCurve (fun t : ℝ => Φ (n, t)) X := by
  intro t
  have hc : ContMDiff 𝓘(ℝ, ℝ) (J.prod 𝓘(ℝ, ℝ)) ∞ (fun r : ℝ => (n, r)) :=
    contMDiff_const.prodMk contMDiff_id
  have hd := (Φ.contMDiff.comp hc).mdifferentiableAt (by simp) (x := t)
  have he : mfderiv 𝓘(ℝ, ℝ) I (fun r : ℝ => Φ (n, r)) t =
      (1 : ℝ →L[ℝ] ℝ).smulRight (X (Φ (n, t))) := by
    apply ContinuousLinearMap.ext
    intro r
    have hchain := mfderiv_comp_apply t (Φ.contMDiff.mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp)) r
    rw [mfderiv_prod_right] at hchain
    change mfderiv 𝓘(ℝ, ℝ) I (fun q : ℝ => Φ (n, q)) t r =
      mfderiv (J.prod 𝓘(ℝ, ℝ)) I Φ (n, t) (0, r) at hchain
    change mfderiv 𝓘(ℝ, ℝ) I (fun q : ℝ => Φ (n, q)) t r = (show ℝ from r) • X (Φ (n, t))
    exact hchain.trans (hvertical n t r)
  exact he ▸ hd.hasMFDerivAt

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold J ∞ N] [T2Space N] in
/-- Uniqueness identifies the actual global product curves with any complete
normal flow chosen by the pinned ODE API. -/
theorem product_vertical_eq_curveAt
    (Φ : (N × ℝ) ≃ₘ⟮J.prod 𝓘(ℝ, ℝ), I⟯ M)
    (X : Cₛ^∞⟮I; E, TangentSpace I⟯)
    (hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X)
    (hvertical : ∀ n t r, mfderiv (J.prod 𝓘(ℝ, ℝ)) I Φ (n, t) (0, r) =
      r • X (Φ (n, t))) (n : N) (t : ℝ) :
    Φ (n, t) = curveAt X hcomplete (Φ (n, 0)) t := by
  have he := integralCurve_eq_of_agree_zero X (X.contMDiff.of_le (by decide))
    (product_vertical_isMIntegralCurve Φ X hvertical n)
    (curveAt_integralCurve X hcomplete (Φ (n, 0)))
    (by rw [curveAt_zero])
  exact congrFun he t
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [I.Boundaryless]
  [T2Space M] [IsManifold J ∞ N] [T2Space N] in
/-- A genuine global product map with the actual vertical differential makes
the vector field complete; the complete curves are explicitly the product lines. -/
theorem product_vertical_complete
    (Φ : (N × ℝ) ≃ₘ⟮J.prod 𝓘(ℝ, ℝ), I⟯ M)
    (X : Cₛ^∞⟮I; E, TangentSpace I⟯)
    (hvertical : ∀ n t r, mfderiv (J.prod 𝓘(ℝ, ℝ)) I Φ (n, t) (0, r) =
      r • X (Φ (n, t))) :
    ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X := by
  intro x
  let p := Φ.symm x
  refine ⟨fun t => Φ (p.1, t + p.2), ?_, ?_⟩
  · simpa only [zero_add, p, Prod.mk.eta] using Φ.apply_symm_apply x
  · exact (product_vertical_isMIntegralCurve Φ X hvertical p.1).comp_add p.2

end RicciFlow.VolumeDichotomy
