/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.RadialVariation
import RicciFlow.Geometry.LieGroup.TangentBracket
import Mathlib.Analysis.ODE.Gronwall

/-! # Quantitative actual radial-development residual

The estimate uses only the radial velocity and curvature-defect bounds. In
particular it does not require uniform bounds on derivatives of the smooth
coefficient forms, which need not exist for the later mollified family.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold Set
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [T2Space G] [I.Boundaryless]
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

/-- Actual residual bound on a ray through time one. Only coefficient size and
curvature defect enter the bound; the actual derivative equation is proved
from the original group ODE by `hasDerivAt_radialResidual`. -/
theorem norm_radialResidual_le_gronwallBound (γ : ℝ × P → G)
    (hγ : ContMDiff 𝓘(ℝ, ℝ × P) I ∞ γ) (g : G) (hzero : ∀ x, γ (0, x) = g)
    (omega : P → P →L[ℝ] E) (homega : ContDiff ℝ ∞ omega)
    {S : Set (ℝ × P)} (hS : IsOpen S)
    (hode : ∀ q ∈ S, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => γ (s, q.2)) q.1
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (mulInvariantVectorField (I := I) (radialVelocity omega q) (γ q))))
    (x v : P) (hdomain : ∀ t ∈ Icc (0 : ℝ) 1, (t, x) ∈ S)
    {M ε : ℝ} (hvelocity : ∀ t ∈ Icc (0 : ℝ) 1, ‖radialVelocity omega (t, x)‖ ≤ M)
    (hdefect : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖maurerCartanDefect (I := I) (G := G) omega (t • x) v x‖ ≤ ε) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖radialResidual (I := I) γ omega t x v‖ ≤
      gronwallBound 0 (‖tangentBracket (I := I) (G := G)‖ * M) ε t := by
  let W : ℝ → E := fun t => radialResidual (I := I) γ omega t x v
  let F : ℝ → E := fun t =>
    -(tangentBracket (I := I) (G := G) (radialVelocity omega (t, x)) (W t)) +
      t • maurerCartanDefect (I := I) (G := G) omega (t • x) v x
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt W (F t) t :=
    hasDerivAt_radialResidual γ hγ omega homega hS hode (hdomain t ht) v
  have hW : ContinuousOn W (Icc (0 : ℝ) 1) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hinit : ‖W 0‖ ≤ 0 := by rw [show W 0 = 0 from
    radialResidual_zero γ hγ g hzero omega x v, norm_zero]
  have hbound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      ‖F t‖ ≤ (‖tangentBracket (I := I) (G := G)‖ * M) * ‖W t‖ + ε := by
    have htcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have hb : ‖tangentBracket (I := I) (G := G) (radialVelocity omega (t, x)) (W t)‖ ≤
        (‖tangentBracket (I := I) (G := G)‖ * M) * ‖W t‖ := by
      calc _ ≤ ‖tangentBracket (I := I) (G := G)‖ *
          ‖radialVelocity omega (t, x)‖ * ‖W t‖ :=
            (tangentBracket (I := I) (G := G)).le_opNorm₂ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hvelocity t htcc)
            (norm_nonneg (tangentBracket (I := I) (G := G)))) (norm_nonneg (W t))
    have he : ‖t • maurerCartanDefect (I := I) (G := G) omega (t • x) v x‖ ≤ ε := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans (hdefect t htcc)
    exact (norm_add_le _ _).trans (add_le_add (by simpa only [norm_neg] using hb) he)
  have he := norm_le_gronwallBound_of_norm_deriv_right_le hW
    (fun t ht => (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) hinit hbound
  simpa only [sub_zero] using he

end LieGroup
