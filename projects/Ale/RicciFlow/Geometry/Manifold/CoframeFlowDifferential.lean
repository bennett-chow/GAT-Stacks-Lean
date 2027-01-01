/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.CoframeFlow

/-! # Full differential of an actual inverse-coframe flow with varying time -/

noncomputable section
open Set Manifold DifferentialGeometry.Analysis.ODE
open scoped Topology ContDiff Manifold
namespace LocalCoframe
variable {P Q E F H M ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _

set_option backward.isDefEq.respectTransparency false in
/-- When both time and initial point vary, the actual coframe differential
is the time column plus the exponentially transported initial differential.
This is the genuine ordered-flow coordinate recursion, before any group is
constructed. -/
theorem coframe_flow_comp_mfderiv
    (f : ι → PartialDiffeomorph I 𝓘(ℝ, Q) M Q ∞)
    (hcover : ∀ y : M, ∃ i, y ∈ (f i).source)
    (theta : Q → Q →L[ℝ] E) (htheta : ContDiff ℝ ∞ theta)
    (omega : ∀ y : M, TangentSpace I y ≃L[ℝ] E)
    (hinverse : ∀ i, ∀ y ∈ (f i).target, (theta y).IsInvertible)
    (hf : ∀ i, ∀ y ∈ (f i).source,
      (theta (f i y)).comp (mfderiv I 𝓘(ℝ, Q) (f i) y) =
        (omega y).toContinuousLinearMap)
    (B : E →L[ℝ] E →L[ℝ] E)
    (hMC : ∀ i, ∀ y ∈ (f i).target, ∀ a b : Q,
      fderiv ℝ theta y a b - fderiv ℝ theta y b a + B (theta y a) (theta y b) = 0)
    (v : E)
    (hcomplete : ∀ y : M, ∃ γ : ℝ → M, γ 0 = y ∧
      IsMIntegralCurve γ (fun z => (omega z).symm v))
    (τ : P → ℝ) (k : P → M) {U : Set P} (hU : IsOpen U)
    (hτ : ContDiffOn ℝ ∞ τ U) (hk : ContMDiffOn 𝓘(ℝ, P) I ∞ k U)
    {x : P} (hx : x ∈ U) (w : P) :
    omega (curveAt (fun z => (omega z).symm v) hcomplete (k x) (τ x))
      (mfderiv 𝓘(ℝ, P) I
        (fun y => curveAt (fun z => (omega z).symm v) hcomplete (k y) (τ y)) x w) =
      (fderiv ℝ τ x w) • v + NormedSpace.exp ((τ x) • -(B v))
        (omega (k x) (mfderiv 𝓘(ℝ, P) I k x w)) := by
  let V : ∀ y : M, TangentSpace I y := fun y => (omega y).symm v
  let Φ : ℝ × M → M := fun q => curveAt V hcomplete q.2 q.1
  have hV := contMDiff_inverse_coframe_of_charts f hcover theta htheta omega hinverse hf v
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ Φ := contMDiff_curveAt V hV hcomplete
  have hkd := (hk.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hτd := (hτ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hp : HasMFDerivAt 𝓘(ℝ, P) (𝓘(ℝ, ℝ).prod I) (fun y => (τ y, k y)) x
      ((fderiv ℝ τ x).prod (mfderiv 𝓘(ℝ, P) I k x)) :=
    hτd.hasFDerivAt.hasMFDerivAt.prodMk hkd.hasMFDerivAt
  have hd := mfderiv_comp x (hΦ.mdifferentiableAt (by simp)) hp.mdifferentiableAt
  rw [hp.mfderiv] at hd
  have hvary := congrArg (fun T : P →L[ℝ] F => T w) hd
  change mfderiv 𝓘(ℝ, P) I (fun y => Φ (τ y, k y)) x w =
    mfderiv (𝓘(ℝ, ℝ).prod I) I Φ (τ x, k x)
      (fderiv ℝ τ x w, mfderiv 𝓘(ℝ, P) I k x w) at hvary
  rw [mfderiv_prod_eq_add_apply (hΦ.mdifferentiableAt (by simp))] at hvary
  have ht := (curveAt_integralCurve V hcomplete (k x) (τ x)).mfderiv
  have hfixedSmooth : ContMDiff I I ∞ (fun y => Φ (τ x, y)) :=
    hΦ.comp (contMDiff_const.prodMk contMDiff_id)
  have hfixed := mfderiv_comp x
    (hfixedSmooth.mdifferentiableAt (by simp)) hkd
  have hfixedw := congrArg (fun T : P →L[ℝ] F => T w) hfixed
  change mfderiv 𝓘(ℝ, P) I (fun y => Φ (τ x, k y)) x w =
    mfderiv I I (fun y => Φ (τ x, y)) (k x) (mfderiv 𝓘(ℝ, P) I k x w) at hfixedw
  change omega (Φ (τ x, k x))
    (mfderiv 𝓘(ℝ, P) I (fun y => Φ (τ y, k y)) x w) = _
  rw [hvary, map_add, ← hfixedw]
  have htime : mfderiv 𝓘(ℝ, ℝ) I (fun s => Φ (s, k x)) (τ x)
      (fderiv ℝ τ x w) = (fderiv ℝ τ x w) • V (Φ (τ x, k x)) := by
    rw [ht]
    rfl
  rw [htime, map_smul]
  have hcancel : omega (Φ (τ x, k x)) (V (Φ (τ x, k x))) = v :=
    (omega (Φ (τ x, k x))).apply_symm_apply v
  rw [hcancel]
  congr 1
  exact coframe_flow_parameter_eq_exp f hcover theta htheta omega hinverse hf B hMC
    v hcomplete k hU hk hx w (τ x)

end LocalCoframe
