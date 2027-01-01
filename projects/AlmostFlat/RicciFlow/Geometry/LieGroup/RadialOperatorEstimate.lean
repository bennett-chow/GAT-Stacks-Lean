/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.RadialEstimate

/-! # Operator-norm error of the actual developing-map differential -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold Set
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The actual transverse differential error as an operator in the original
model norms. It is the actual logarithmic differential minus the given form. -/
def radialResidualMap (γ : ℝ × P → G) (omega : P → P →L[ℝ] E) (t : ℝ) (x : P) :
    P →L[ℝ] E :=
  (show (ℝ × P) →L[ℝ] E from
    leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, ℝ × P)) γ (t, x)).comp
      (ContinuousLinearMap.inr ℝ ℝ P) - t • omega (t • x)

@[simp] theorem radialResidualMap_apply (γ : ℝ × P → G) (omega : P → P →L[ℝ] E)
    (t : ℝ) (x v : P) :
    radialResidualMap (I := I) γ omega t x v = radialResidual (I := I) γ omega t x v := rfl

private theorem gronwallBound_zero_mul (K ε a t : ℝ) :
    gronwallBound 0 K (ε * a) t = gronwallBound 0 K ε t * a := by
  by_cases hK : K = 0
  · simp only [hK, gronwallBound_K0]
    ring
  · simp only [gronwallBound_of_K_ne_0 hK]
    ring

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] [T2Space G] [I.Boundaryless]
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

/-- An actual operator-norm residual bound, uniform over unit tangent directions.
The forcing hypothesis bounds the curvature defect only, not its two separate
coefficient-derivative terms. -/
theorem norm_radialResidualMap_le_gronwallBound (γ : ℝ × P → G)
    (hγ : ContMDiff 𝓘(ℝ, ℝ × P) I ∞ γ) (g : G) (hzero : ∀ x, γ (0, x) = g)
    (omega : P → P →L[ℝ] E) (homega : ContDiff ℝ ∞ omega)
    {S : Set (ℝ × P)} (hS : IsOpen S)
    (hode : ∀ q ∈ S, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => γ (s, q.2)) q.1
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (mulInvariantVectorField (I := I) (radialVelocity omega q) (γ q))))
    (x : P) (hdomain : ∀ t ∈ Icc (0 : ℝ) 1, (t, x) ∈ S)
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hvelocity : ∀ t ∈ Icc (0 : ℝ) 1, ‖radialVelocity omega (t, x)‖ ≤ M)
    (hdefect : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : P,
      ‖maurerCartanDefect (I := I) (G := G) omega (t • x) v x‖ ≤ ε * ‖v‖)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖radialResidualMap (I := I) γ omega t x‖ ≤
      gronwallBound 0 (‖tangentBracket (I := I) (G := G)‖ * M) ε t := by
  have hK : 0 ≤ ‖tangentBracket (I := I) (G := G)‖ * M :=
    mul_nonneg (norm_nonneg (tangentBracket (I := I) (G := G))) hM
  have hC : 0 ≤ gronwallBound 0 (‖tangentBracket (I := I) (G := G)‖ * M) ε t := by
    simpa only [gronwallBound_x0] using (gronwallBound_mono le_rfl hε hK ht.1)
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro v
  have hv := norm_radialResidual_le_gronwallBound γ hγ g hzero omega homega hS hode
    x v hdomain hvelocity (fun s hs => hdefect s hs v) t ht
  simpa only [radialResidualMap_apply, gronwallBound_zero_mul] using hv

/-- A single bound valid for the entire time interval, ready for uniform
curvature-defect convergence. The bound tends to zero with the defect size. -/
theorem norm_radialResidualMap_le_gronwallBound_one (γ : ℝ × P → G)
    (hγ : ContMDiff 𝓘(ℝ, ℝ × P) I ∞ γ) (g : G) (hzero : ∀ x, γ (0, x) = g)
    (omega : P → P →L[ℝ] E) (homega : ContDiff ℝ ∞ omega)
    {S : Set (ℝ × P)} (hS : IsOpen S)
    (hode : ∀ q ∈ S, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => γ (s, q.2)) q.1
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (mulInvariantVectorField (I := I) (radialVelocity omega q) (γ q))))
    (x : P) (hdomain : ∀ t ∈ Icc (0 : ℝ) 1, (t, x) ∈ S)
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hvelocity : ∀ t ∈ Icc (0 : ℝ) 1, ‖radialVelocity omega (t, x)‖ ≤ M)
    (hdefect : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : P,
      ‖maurerCartanDefect (I := I) (G := G) omega (t • x) v x‖ ≤ ε * ‖v‖)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖radialResidualMap (I := I) γ omega t x‖ ≤
      gronwallBound 0 (‖tangentBracket (I := I) (G := G)‖ * M) ε 1 :=
  (norm_radialResidualMap_le_gronwallBound γ hγ g hzero omega homega hS hode x hdomain
    hM hε hvelocity hdefect ht).trans
      (gronwallBound_mono le_rfl hε
        (mul_nonneg (norm_nonneg (tangentBracket (I := I) (G := G))) hM) ht.2)

end LieGroup
