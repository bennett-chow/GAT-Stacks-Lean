/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.HessianExtrema
import DifferentialGeometry.Analysis.Calculus.SecondDerivative.Minimum

/-!
# Hessian comparison at contact with a regular level

At a nearest point of a smooth upper distance support restricted to a potential
level, use a curve on the level. The second derivative of the potential along
the curve vanishes. The acceleration terms in the two covariant Hessian
identities cancel because the two differentials are proportional at contact.
-/

open Set Manifold Filter Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
noncomputable section
namespace BryantBlueprint.SphericalEnd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Along any smooth tangent curve in a potential level, an upper distance
support with a minimum there has the asserted lower tangential Hessian bound.
Only C² germs at the contact are used. -/
theorem abstractHessian_le_at_level_contact (g : SmoothRiemannianMetric I M)
    {f r : M → ℝ} {γ : ℝ → M} (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ 0)
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f (γ 0)) (hr : ContMDiffAt I 𝓘(ℝ, ℝ) 2 r (γ 0))
    (heq : (f ∘ γ) =ᶠ[𝓝 0] fun _ => f (γ 0)) (hmin : IsLocalMin (r ∘ γ) 0)
    {b : ℝ} (hd : mvfderiv I r (γ 0) = b • mvfderiv I f (γ 0)) :
    let v := mfderiv 𝓘(ℝ, ℝ) I γ 0 ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1)
    b * abstractHessian g f (γ 0) v v ≤ abstractHessian g r (γ 0) v v := by
  have chain (F : M → ℝ) (hF : ContMDiffAt I 𝓘(ℝ, ℝ) 2 F (γ 0)) := by
    have hσ : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) 2 (T% F) (γ 0) :=
      (contMDiffAt_section (F := ℝ) (E := Bundle.Trivial M ℝ) (γ 0)).mpr hF
    have h := (CovariantDerivative.trivial I M ℝ).derivAlongWithin_derivAlongWithin_section
      inferInstance (LeviCivita g) (J := univ) Filter.univ_mem hγ hσ
    dsimp only at h
    simp only [CovariantDerivative.derivAlongWithin_trivial, derivWithin_univ, mfderivWithin_univ,
      CovariantDerivative.trivial_apply,
      CovariantDerivative.hessian_trivial_eq_cotangentCov _ hF] at h
    exact h
  have hF := chain f hf
  have hR := chain r hr
  have hzero : deriv (deriv (f ∘ γ)) 0 = 0 := by
    simpa only [deriv_const', deriv_const] using heq.deriv.deriv_eq
  have hnon := DifferentialGeometry.Analysis.second_deriv_nonneg_of_isLocalMin hmin
    (hr.continuousAt.comp hγ.continuousAt)
  rw [hd, smul_apply, smul_eq_mul] at hR
  change 0 ≤ deriv (deriv (fun t => r (γ t))) 0 at hnon
  change deriv (deriv (fun t => f (γ t))) 0 = 0 at hzero
  rw [hF] at hzero
  rw [hR] at hnon
  dsimp only [abstractHessian]
  nlinarith [congrArg (fun z : ℝ => b * z) hzero]

end BryantBlueprint.SphericalEnd
