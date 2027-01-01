/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.CoframeFlow

/-! # Intrinsic coframe transport by an actual complete flow -/

noncomputable section
open Set Manifold DifferentialGeometry.Analysis.ODE
open scoped Topology ContDiff Manifold
namespace LocalCoframe
variable {Q E F H M ι : Type*}
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _

set_option backward.isDefEq.respectTransparency false in
/-- The intrinsic derivative of the actual complete inverse-coframe flow
transports the coframe by exp(-t B(v)). This is an equality of the actual
manifold differential, valid for every tangent vector and every time. -/
theorem coframe_flow_mfderiv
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
    (t : ℝ) (p : M) (u : TangentSpace I p) :
    omega (curveAt (fun z => (omega z).symm v) hcomplete p t)
      (mfderiv I I (fun y => curveAt (fun z => (omega z).symm v) hcomplete y t) p u) =
    NormedSpace.exp (t • -(B v)) (omega p u) := by
  let V : ∀ y : M, TangentSpace I y := fun y => (omega y).symm v
  let Φ : M → M := fun y => curveAt V hcomplete y t
  have hV := contMDiff_inverse_coframe_of_charts f hcover theta htheta omega hinverse hf v
  have hΦ : ContMDiff I I ∞ Φ :=
    (contMDiff_curveAt V hV hcomplete).comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨i, hi⟩ := hcover p
  let c := f i
  have hcp : c p ∈ c.target := c.toPartialEquiv.map_source hi
  have hleft : c.symm (c p) = p := c.toPartialEquiv.left_inv hi
  have hcd := (c.contMDiffOn.contMDiffAt (c.open_source.mem_nhds hi)).mdifferentiableAt
    (by simp)
  have hcid := (c.symm.contMDiffOn.contMDiffAt (c.open_target.mem_nhds hcp)).mdifferentiableAt
    (by simp)
  have he : (c.symm ∘ c : M → M) =ᶠ[𝓝 p] id := by
    filter_upwards [c.open_source.mem_nhds hi] with y hy
    exact c.toPartialEquiv.left_inv hy
  have hcancel : (mfderiv 𝓘(ℝ, Q) I c.symm (c p)).comp
      (mfderiv I 𝓘(ℝ, Q) c p) = ContinuousLinearMap.id ℝ F := by
    calc _ = mfderiv I I (c.symm ∘ c) p := (mfderiv_comp p hcid hcd).symm
      _ = mfderiv I I id p := he.mfderiv_eq
      _ = _ := mfderiv_id
  have hcancelu := congrArg (fun T : F →L[ℝ] F => T u) hcancel
  change mfderiv 𝓘(ℝ, Q) I c.symm (c p) (mfderiv I 𝓘(ℝ, Q) c p u) = u at hcancelu
  have hraw := coframe_flow_parameter_eq_exp f hcover theta htheta omega hinverse hf B hMC
    v hcomplete c.symm c.open_target c.symm.contMDiffOn hcp
    (mfderiv I 𝓘(ℝ, Q) c p u) t
  have hd := mfderiv_comp (c p) (hΦ.mdifferentiableAt (by simp)) hcid
  have hd' : mfderiv 𝓘(ℝ, Q) I (fun y => Φ (c.symm y)) (c p) =
      (mfderiv I I Φ p).comp (mfderiv 𝓘(ℝ, Q) I c.symm (c p)) := by
    have hdpoint : (mfderiv I I Φ (c.symm (c p)) : F →L[ℝ] F) =
        mfderiv I I Φ p := by
      congr 1
    exact hd.trans (congrArg (fun T : F →L[ℝ] F =>
      (T.comp (mfderiv 𝓘(ℝ, Q) I c.symm (c p)) : Q →L[ℝ] F)) hdpoint)
  change omega (Φ (c.symm (c p)))
    (mfderiv 𝓘(ℝ, Q) I (fun y => Φ (c.symm y)) (c p)
      (mfderiv I 𝓘(ℝ, Q) c p u)) =
    NormedSpace.exp (t • -(B v)) (omega (c.symm (c p))
      (mfderiv 𝓘(ℝ, Q) I c.symm (c p) (mfderiv I 𝓘(ℝ, Q) c p u))) at hraw
  rw [hd'] at hraw
  change omega (Φ (c.symm (c p)))
    (mfderiv I I Φ p (mfderiv 𝓘(ℝ, Q) I c.symm (c p)
      (mfderiv I 𝓘(ℝ, Q) c p u))) =
    NormedSpace.exp (t • -(B v)) (omega (c.symm (c p))
      (mfderiv 𝓘(ℝ, Q) I c.symm (c p) (mfderiv I 𝓘(ℝ, Q) c p u))) at hraw
  rw [hcancelu] at hraw
  exact Eq.mp (congrArg (fun y : M =>
    omega (Φ y) (mfderiv I I Φ p u) = NormedSpace.exp (t • -(B v)) (omega y u)) hleft) hraw

end LocalCoframe
