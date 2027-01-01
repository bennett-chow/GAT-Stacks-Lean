/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.CoframeEvolution
import DifferentialGeometry.Analysis.ODE.Flow.CompactSupport

/-! # Actual complete inverse-coframe flows transport the coframe exponentially -/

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
/-- The actual complete flow of an inverse-coframe field transports every
parametrized tangent vector by `exp(-t B(v))`. Smooth dependence, its actual
ODE and the exponential transport law are derived; no flow or group law is
postulated. -/
theorem coframe_flow_parameter_eq_exp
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
    (k : P → M) {U : Set P} (hU : IsOpen U) (hk : ContMDiffOn 𝓘(ℝ, P) I ∞ k U)
    {x : P} (hx : x ∈ U) (w : P) (t : ℝ) :
    omega (curveAt (fun z => (omega z).symm v) hcomplete (k x) t)
      (mfderiv 𝓘(ℝ, P) I
        (fun y => curveAt (fun z => (omega z).symm v) hcomplete (k y) t) x w) =
      NormedSpace.exp (t • -(B v)) (omega (k x) (mfderiv 𝓘(ℝ, P) I k x w)) := by
  let V : ∀ y : M, TangentSpace I y := fun y => (omega y).symm v
  have hV := contMDiff_inverse_coframe_of_charts f hcover theta htheta omega hinverse hf v
  let γ : ℝ × P → M := fun q => curveAt V hcomplete (k q.2) q.1
  have hfst : ContMDiffOn 𝓘(ℝ, ℝ × P) 𝓘(ℝ, ℝ) ∞
      (Prod.fst : ℝ × P → ℝ) (univ ×ˢ U) := contDiff_fst.contMDiff.contMDiffOn
  have hsnd : ContMDiffOn 𝓘(ℝ, ℝ × P) 𝓘(ℝ, P) ∞
      (Prod.snd : ℝ × P → P) (univ ×ˢ U) := contDiff_snd.contMDiff.contMDiffOn
  have hp : ContMDiffOn 𝓘(ℝ, ℝ × P) (𝓘(ℝ, ℝ).prod I) ∞
      (fun q : ℝ × P => (q.1, k q.2)) (univ ×ˢ U) :=
    hfst.prodMk (hk.comp hsnd (fun _ hq => hq.2))
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ × P) I ∞ γ (univ ×ˢ U) :=
    (contMDiff_curveAt V hV hcomplete).comp_contMDiffOn hp
  have htime (q : ℝ × P) (hq : q ∈ univ ×ˢ U) :
      omega (γ q) (mfderiv 𝓘(ℝ, ℝ × P) I γ q (1, 0)) = v := by
    have hl : HasFDerivAt (fun s : ℝ => (s, q.2)) (ContinuousLinearMap.inl ℝ ℝ P) q.1 :=
      (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
    have hd := ((hγ.contMDiffAt ((isOpen_univ.prod hU).mem_nhds hq)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp q.1 hl.hasMFDerivAt
    have hactual := curveAt_integralCurve V hcomplete (k q.2) q.1
    have heq := congrArg (fun T : ℝ →L[ℝ] F => T 1) (hd.mfderiv.symm.trans hactual.mfderiv)
    have ht : mfderiv 𝓘(ℝ, ℝ × P) I γ q (1, 0) = V (γ q) := by
      change mfderiv 𝓘(ℝ, ℝ × P) I γ q (1, 0) = (1 : ℝ) • V (γ q) at heq
      simpa only [one_smul] using heq
    rw [ht]
    exact (omega (γ q)).apply_symm_apply v
  have hslice (s : ℝ) :
      mfderiv 𝓘(ℝ, P) I (fun y => γ (s, y)) x w =
        mfderiv 𝓘(ℝ, ℝ × P) I γ (s, x) (0, w) := by
    have hl : HasFDerivAt (fun y : P => (s, y)) (ContinuousLinearMap.inr ℝ ℝ P) x :=
      (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
    have hd := mfderiv_comp x
      ((hγ.contMDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ s, hx⟩)).mdifferentiableAt
        (by simp)) hl.hasMFDerivAt.mdifferentiableAt
    rw [hl.hasMFDerivAt.mfderiv] at hd
    exact congrArg (fun T : P →L[ℝ] F => T w) hd
  have hz : (fun y => γ (0, y)) = k := by funext y; exact curveAt_zero V hcomplete (k y)
  have he := coframe_pullback_parameter_eq_exp f hcover theta htheta
    (fun y => (omega y).toContinuousLinearMap) hf B hMC γ v hU hγ htime hx w t
  rw [← hslice t, ← hslice 0, hz] at he
  change omega (curveAt V hcomplete (k x) t)
    (mfderiv 𝓘(ℝ, P) I (fun y => curveAt V hcomplete (k y) t) x w) =
    NormedSpace.exp (t • -(B v))
      (omega (curveAt V hcomplete (k x) 0) (mfderiv 𝓘(ℝ, P) I k x w)) at he
  rw [curveAt_zero V hcomplete (k x)] at he
  exact he

end LocalCoframe
