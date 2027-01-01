/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.MaurerCartanVariation

/-! # Actual radial development residual equation

For a smooth Lie-algebra-valued one-form, the actual invariant radial ODE has a
transverse differential defect satisfying a linear equation. Its forcing is
exactly the radial contraction of the Maurer–Cartan defect. No flatness, supplied
transverse derivatives, or estimates for individual coefficient derivatives are
assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Radial contraction of a vector-valued one-form based at the origin. -/
def radialVelocity (omega : P → P →L[ℝ] E) (q : ℝ × P) : E := omega (q.1 • q.2) q.2

/-- Smooth coefficients give a smooth radial ODE velocity. -/
theorem contDiff_radialVelocity (omega : P → P →L[ℝ] E) (homega : ContDiff ℝ ∞ omega) :
    ContDiff ℝ ∞ (radialVelocity omega) :=
  (homega.comp (contDiff_fst.smul contDiff_snd)).clm_apply contDiff_snd

private theorem fderiv_radialVelocity_parameter (omega : P → P →L[ℝ] E)
    (homega : ContDiff ℝ ∞ omega) (t : ℝ) (x v : P) :
    fderiv ℝ (radialVelocity omega) (t, x) (0, v) =
      omega (t • x) v + t • fderiv ℝ omega (t • x) v x := by
  let D : (ℝ × P) →L[ℝ] P :=
    t • ContinuousLinearMap.snd ℝ ℝ P + (ContinuousLinearMap.fst ℝ ℝ P).smulRight x
  have hi : HasFDerivAt (fun q : ℝ × P => q.1 • q.2) D (t, x) :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := (t, x))).smul
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (t, x)))
  have ho : HasFDerivAt (fun q : ℝ × P => omega (q.1 • q.2))
      ((fderiv ℝ omega (t • x)).comp D) (t, x) :=
    (homega.differentiable (by simp) (t • x)).hasFDerivAt.comp (t, x) hi
  have h := (ho.clm_apply (hasFDerivAt_snd (𝕜 := ℝ))).fderiv
  change fderiv ℝ (fun q : ℝ × P => omega (q.1 • q.2) q.2) (t, x) (0, v) = _
  rw [h]
  simp [D]

private theorem hasDerivAt_radialCoefficient (omega : P → P →L[ℝ] E)
    (homega : ContDiff ℝ ∞ omega) (t : ℝ) (x v : P) :
    HasDerivAt (fun s : ℝ => s • omega (s • x) v)
      (omega (t • x) v + t • fderiv ℝ omega (t • x) x v) t := by
  have h := (((homega.differentiable (by simp) (t • x)).hasFDerivAt.comp t
    ((hasDerivAt_id t).smul_const x).hasFDerivAt).hasDerivAt.clm_apply
      (hasDerivAt_const t v))
  have hd := (hasDerivAt_id t).smul h
  convert hd using 1
  · rfl
  · simp [add_comm]

variable [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [FiniteDimensional ℝ P] [T2Space G] [I.Boundaryless]
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

/-- The actual coordinate curvature defect `domega + [omega,omega]`. -/
def maurerCartanDefect (omega : P → P →L[ℝ] E) (x u v : P) : E :=
  fderiv ℝ omega x u v - fderiv ℝ omega x v u +
    (show E from (⁅(show GroupLieAlgebra I G from omega x u),
      (show GroupLieAlgebra I G from omega x v)⁆ : GroupLieAlgebra I G))

/-- Difference between the actual transverse logarithmic derivative of a radial
solution and the prescribed radial coefficient. -/
def radialResidual (γ : ℝ × P → G) (omega : P → P →L[ℝ] E)
    (t : ℝ) (x v : P) : E :=
  (show E from leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, ℝ × P))
    γ (t, x) (0, v)) - t • omega (t • x) v

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] [T2Space G] [I.Boundaryless] in
/-- The radial residual is initially zero for an actual constant initial slice. -/
theorem radialResidual_zero (γ : ℝ × P → G)
    (hγ : ContMDiff 𝓘(ℝ, ℝ × P) I ∞ γ) (g : G) (hzero : ∀ x, γ (0, x) = g)
    (omega : P → P →L[ℝ] E) (x v : P) :
    radialResidual (I := I) γ omega 0 x v = 0 := by
  change (show E from leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, ℝ × P))
    γ (0, x) (0, v)) - (0 : ℝ) • omega ((0 : ℝ) • x) v = 0
  rw [leftTrivializedDifferential_parameter_eq_zero_of_initial γ hγ g hzero,
    zero_smul, sub_zero]

/-- The actual residual equation, including the curvature-defect forcing and
its sign. It applies before flatness and before taking any weak limit. -/
theorem hasDerivAt_radialResidual (γ : ℝ × P → G)
    (hγ : ContMDiff 𝓘(ℝ, ℝ × P) I ∞ γ)
    (omega : P → P →L[ℝ] E) (homega : ContDiff ℝ ∞ omega)
    {S : Set (ℝ × P)} (hS : IsOpen S)
    (hode : ∀ q ∈ S, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => γ (s, q.2)) q.1
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (mulInvariantVectorField (I := I) (radialVelocity omega q) (γ q))))
    {t : ℝ} {x : P} (htx : (t, x) ∈ S) (v : P) :
    HasDerivAt (fun s => radialResidual (I := I) γ omega s x v)
      (-(show E from (⁅(show GroupLieAlgebra I G from radialVelocity omega (t, x)),
        (show GroupLieAlgebra I G from radialResidual (I := I) γ omega t x v)⁆ :
          GroupLieAlgebra I G)) +
        t • maurerCartanDefect (I := I) (G := G) omega (t • x) v x) t := by
  have hη := hasDerivAt_leftTrivializedDifferential_parameter γ hγ
    (radialVelocity omega) hS hode htx v
  apply (hη.sub (hasDerivAt_radialCoefficient omega homega t x v)).congr_deriv
  rw [fderiv_radialVelocity_parameter omega homega]
  let a : GroupLieAlgebra I G := fderiv ℝ omega (t • x) v x
  let c : GroupLieAlgebra I G := fderiv ℝ omega (t • x) x v
  let z : GroupLieAlgebra I G := omega (t • x) v
  let b : GroupLieAlgebra I G := omega (t • x) x
  let η : GroupLieAlgebra I G :=
    leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, ℝ × P)) γ (t, x) (0, v)
  change (z + t • a - ⁅b, η⁆ - (z + t • c) : GroupLieAlgebra I G) =
    -⁅b, η - t • z⁆ + t • (a - c + ⁅z, b⁆)
  rw [lie_sub, lie_smul, ← lie_skew z b, smul_add, smul_sub, smul_neg]
  abel

end LieGroup
