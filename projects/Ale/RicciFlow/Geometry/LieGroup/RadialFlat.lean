/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.RadialVariation
import RicciFlow.Geometry.LieGroup.TangentBracket
import DifferentialGeometry.Analysis.ODE.Flow.Interval

/-! # Flatness forces the actual radial differential defect to vanish

The actual residual equation becomes a homogeneous linear ODE when the given
form is flat along the ray. Its coefficient is the canonical adjoint operator
in the existing model norm. Native linear-ODE uniqueness then proves that the
actual transverse differential equals the prescribed radial one-form.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold DifferentialGeometry.Analysis.ODE.Flow
open scoped Manifold ContDiff Topology
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [T2Space G] [I.Boundaryless]
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

/-- Flatness along a ray and a constant initial slice force the actual radial
residual to vanish on every time interval containing zero. -/
theorem radialResidual_eq_zero_of_flat (γ : ℝ × P → G)
    (hγ : ContMDiff 𝓘(ℝ, ℝ × P) I ∞ γ) (g : G) (hzero : ∀ x, γ (0, x) = g)
    (omega : P → P →L[ℝ] E) (homega : ContDiff ℝ ∞ omega)
    {S : Set (ℝ × P)} (hS : IsOpen S)
    (hode : ∀ q ∈ S, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => γ (s, q.2)) q.1
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (mulInvariantVectorField (I := I) (radialVelocity omega q) (γ q))))
    {J : Set ℝ} (hJ : J.OrdConnected) (h₀ : (0 : ℝ) ∈ J) (x v : P)
    (hdomain : ∀ t ∈ J, (t, x) ∈ S)
    (hflat : ∀ t ∈ J, maurerCartanDefect (I := I) (G := G) omega (t • x) v x = 0) :
    ∀ t ∈ J, radialResidual (I := I) γ omega t x v = 0 := by
  let A : ℝ → E →L[ℝ] E := fun t =>
    -(tangentBracket (I := I) (G := G) (radialVelocity omega (t, x)))
  have hA : Continuous A := ((tangentBracket (I := I) (G := G)).continuous.comp
    ((contDiff_radialVelocity omega homega).continuous.comp
      (continuous_id.prodMk continuous_const))).neg
  have hZ (t : ℝ) (ht : t ∈ J) :
      HasDerivWithinAt (fun s => radialResidual (I := I) γ omega s x v)
        (A t (radialResidual (I := I) γ omega t x v)) J t := by
    have h := hasDerivAt_radialResidual γ hγ omega homega hS hode (hdomain t ht) v
    rw [hflat t ht, smul_zero, add_zero] at h
    exact h.hasDerivWithinAt
  have hW (t : ℝ) (_ht : t ∈ J) :
      HasDerivWithinAt (fun _ : ℝ => (0 : E)) (A t 0) J t := by
    simpa only [map_zero] using (hasDerivAt_const t (0 : E)).hasDerivWithinAt (s := J)
  exact linear_ode_unique_on_interval hJ h₀ hA.continuousOn hZ hW
    (radialResidual_zero γ hγ g hzero omega x v)

end LieGroup
