import DifferentialGeometry.Bundle.TangentSpace
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Second directional derivatives under an actual parameter map

A vector field that is the pushforward of the same constant model vector
converts its second directional derivative to the actual second Frechet
derivative of the pullback. The first-order pushforward equality is local.
No coordinate Laplacian or desired second-order conclusion is assumed.
-/

noncomputable section
open DifferentialGeometry Filter
open scoped Manifold ContDiff Topology

namespace IndexTheory.SpinCIndex
variable {E H M F D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The same pushed-forward constant vector differentiates the original
pullback twice. No local inverse or normal-coordinate choice is required for
this chain-rule statement. -/
theorem secondDirectionalDerivative_pullback
    {Φ : D → M} {W : M → F} {u : D} (v : D) (X : ∀ y, TangentSpace I y)
    (hΦ : ContMDiffAt 𝓘(ℝ, D) I 2 Φ u)
    (hW : ContMDiffAt I 𝓘(ℝ, F) 2 W (Φ u))
    (hDW : MDifferentiableAt I 𝓘(ℝ, F)
      (fun y => mvfderiv I W y (X y)) (Φ u))
    (hX : ∀ᶠ z in 𝓝 u,
      mfderiv 𝓘(ℝ, D) I Φ z
        ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, D)) z).symm v) = X (Φ z)) :
    mvfderiv I (fun y => mvfderiv I W y (X y)) (Φ u) (X (Φ u)) =
      fderiv ℝ (fderiv ℝ (fun z => W (Φ z))) u v v := by
  have hΦnear : ∀ᶠ z in 𝓝 u, MDifferentiableAt 𝓘(ℝ, D) I Φ z :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hΦ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))).mono
      (fun _ hz => hz.mdifferentiableAt (by simp))
  have hWnear : ∀ᶠ y in 𝓝 (Φ u), MDifferentiableAt I 𝓘(ℝ, F) W y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hW.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))).mono
      (fun _ hy => hy.mdifferentiableAt (by simp))
  have heq : (fun z => mvfderiv I W (Φ z) (X (Φ z))) =ᶠ[𝓝 u]
      (fun z => fderiv ℝ (fun w => W (Φ w)) z v) := by
    filter_upwards [hΦnear, hΦ.continuousAt hWnear, hX] with z hΦz hWz hXz
    have h := mvfderiv_comp_apply z hWz hΦz
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, D)) z).symm v)
    rw [mvfderiv_model_apply_eq_fderiv, ContinuousLinearEquiv.apply_symm_apply, hXz] at h
    exact h.symm
  have houter := mvfderiv_comp_apply u hDW (hΦ.mdifferentiableAt (by norm_num))
    ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, D)) u).symm v)
  rw [mvfderiv_model_apply_eq_fderiv, ContinuousLinearEquiv.apply_symm_apply,
    hX.self_of_nhds] at houter
  have hcomp : ContDiffAt ℝ 2 (fun z => W (Φ z)) u := (hW.comp u hΦ).contDiffAt
  have hd := congrArg (fun A : D →L[ℝ] F => A v) heq.fderiv_eq
  rw [fderiv_clm_apply
      ((hcomp.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
      (differentiableAt_const v)] at hd
  simpa using houter.symm.trans hd

end IndexTheory.SpinCIndex
