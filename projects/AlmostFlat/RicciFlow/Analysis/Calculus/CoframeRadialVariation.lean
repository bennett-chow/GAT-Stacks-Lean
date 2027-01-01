/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.OneFormVariation

/-! # Actual radial differential defects in a local Maurer–Cartan coframe

The coefficient bracket is an actual continuous bilinear map in the original
norm. The target may be a local coframe in a normed space, with no group.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace LocalCoframe
variable {P Q E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual antisymmetric derivative plus the coefficient bracket. -/
def radialDefect (B : E →L[ℝ] E →L[ℝ] E) (omega : P → P →L[ℝ] E)
    (x u v : P) : E :=
  fderiv ℝ omega x u v - fderiv ℝ omega x v u + B (omega x u) (omega x v)

/-- The actual pullback transverse component minus the prescribed radial one. -/
def radialResidual (theta : Q → Q →L[ℝ] E) (γ : ℝ × P → Q)
    (omega : P → P →L[ℝ] E) (t : ℝ) (x v : P) : E :=
  theta (γ (t, x)) (fderiv ℝ γ (t, x) (0, v)) - t • omega (t • x) v

private theorem fderiv_velocity (omega : P → P →L[ℝ] E)
    (homega : ContDiff ℝ ∞ omega) (t : ℝ) (x v : P) :
    fderiv ℝ (fun q : ℝ × P => omega (q.1 • q.2) q.2) (t, x) (0, v) =
      omega (t • x) v + t • fderiv ℝ omega (t • x) v x := by
  let D : (ℝ × P) →L[ℝ] P :=
    t • ContinuousLinearMap.snd ℝ ℝ P + (ContinuousLinearMap.fst ℝ ℝ P).smulRight x
  have hi : HasFDerivAt (fun q : ℝ × P => q.1 • q.2) D (t, x) :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := (t, x))).smul
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (t, x)))
  have ho : HasFDerivAt (fun q : ℝ × P => omega (q.1 • q.2))
      ((fderiv ℝ omega (t • x)).comp D) (t, x) :=
    (homega.differentiable (by simp) (t • x)).hasFDerivAt.comp (t, x) hi
  rw [(ho.clm_apply (hasFDerivAt_snd (𝕜 := ℝ))).fderiv]
  simp [D]

private theorem hasDerivAt_coefficient (omega : P → P →L[ℝ] E)
    (homega : ContDiff ℝ ∞ omega) (t : ℝ) (x v : P) :
    HasDerivAt (fun s : ℝ => s • omega (s • x) v)
      (omega (t • x) v + t • fderiv ℝ omega (t • x) x v) t := by
  have h := (((homega.differentiable (by simp) (t • x)).hasFDerivAt.comp t
    ((hasDerivAt_id t).smul_const x).hasFDerivAt).hasDerivAt.clm_apply
      (hasDerivAt_const t v))
  convert (hasDerivAt_id t).smul h using 1
  · rfl
  · simp [add_comm]

/-- A locally constant initial slice gives zero actual radial residual. The
initial slice need only be constant on the original open parameter domain. -/
theorem radialResidual_zero (theta : Q → Q →L[ℝ] E) (γ : ℝ × P → Q)
    {U : Set P} (hU : IsOpen U) {x : P} (hx : x ∈ U)
    (hg : DifferentiableAt ℝ γ (0, x)) (z₀ : Q) (hzero : ∀ y ∈ U, γ (0, y) = z₀)
    (omega : P → P →L[ℝ] E) (v : P) :
    radialResidual theta γ omega 0 x v = 0 := by
  have hi : HasFDerivAt (fun y : P => ((0 : ℝ), y))
      ((0 : P →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ P)) x :=
    (hasFDerivAt_const (0 : ℝ) x).prodMk (hasFDerivAt_id x)
  have hd := hg.hasFDerivAt.comp x hi
  have he : (fun y => γ (0, y)) =ᶠ[𝓝 x] (fun _ => z₀) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hzero y hy
  have hz := hd.unique ((hasFDerivAt_const z₀ x).congr_of_eventuallyEq he)
  have hzv := congrArg (fun T : P →L[ℝ] Q => T v) hz
  simpa [radialResidual] using congrArg (theta (γ (0, x))) hzv

/-- The actual transverse defect satisfies a forced linear ODE. Its forcing
is exactly the original form's antisymmetric Maurer–Cartan defect; individual
coefficient derivatives are not bounded or assumed to converge. -/
theorem hasDerivAt_radialResidual
    (theta : Q → Q →L[ℝ] E) (htheta : ContDiff ℝ ∞ theta)
    (B : E →L[ℝ] E →L[ℝ] E) (hskew : ∀ a b, B a b = -B b a)
    {U : Set Q} (hMC : ∀ z ∈ U, ∀ u v : Q,
      fderiv ℝ theta z u v - fderiv ℝ theta z v u + B (theta z u) (theta z v) = 0)
    (γ : ℝ × P → Q) (omega : P → P →L[ℝ] E) (homega : ContDiff ℝ ∞ omega)
    {S : Set (ℝ × P)} (hS : IsOpen S) (hγ : ContDiffOn ℝ ∞ γ S)
    (hstay : MapsTo γ S U)
    (hode : ∀ q ∈ S, theta (γ q) (fderiv ℝ γ q (1, 0)) = omega (q.1 • q.2) q.2)
    {t : ℝ} {x : P} (htx : (t, x) ∈ S) (v : P) :
    HasDerivAt (fun s => radialResidual theta γ omega s x v)
      (-B (omega (t • x) x) (radialResidual theta γ omega t x v) +
        t • radialDefect B omega (t • x) v x) t := by
  have hη := hasDerivAt_oneForm_pullback_parameter theta htheta B hMC γ
    (fun q => omega (q.1 • q.2) q.2) hS hγ hstay hode htx v
  apply (hη.sub (hasDerivAt_coefficient omega homega t x v)).congr_deriv
  rw [fderiv_velocity omega homega]
  dsimp only [radialResidual, radialDefect]
  rw [map_sub, map_smul, hskew (omega (t • x) v) (omega (t • x) x),
    smul_add, smul_sub, smul_neg]
  abel

end LocalCoframe
