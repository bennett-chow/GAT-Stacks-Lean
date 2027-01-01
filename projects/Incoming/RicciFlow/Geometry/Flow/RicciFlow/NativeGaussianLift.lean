/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSmoothRamp

/-! # Gaussian conjugation and the cap on the endpoint bands -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow

/-- Exactly the bounded tilt tested by the shifted physical rows. -/
def nativeCappedShift (L j x : ℝ) : ℝ :=
  min (Real.exp (j * x / 2 - j ^ 2 / 4)) (Real.exp (L ^ 2 / 4 + 3 * L))

/-- Derive both drift derivatives of the weighted one-variable cutoff.
On each band the cap is inactive, uniformly over all offsets. -/
def nativeGaussianLiftContract : Prop :=
  let D := nativePlaneDerivative
  (∀ A : ℝ → ℝ, ContDiff ℝ ∞ A → HasCompactSupport A → (∀ x, 0 ≤ A x) →
    let f := fun x => Real.exp (x ^ 2 / 4) * A x
    ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ (∀ x, 0 ≤ f x) ∧
    ∀ x, D f x = Real.exp (x ^ 2 / 4) * deriv A x ∧
      D (D f) x = Real.exp (x ^ 2 / 4) * deriv (deriv A) x) ∧
  ∀ L j x y r : ℝ, j ∈ Icc 0 L → |x - j| ≤ 5 → |y| ≤ r →
    Real.exp (x ^ 2 / 4) * Real.exp (y ^ 2 / 4) ≤
      Real.exp ((25 + r ^ 2) / 4) * nativeCappedShift L j x

private lemma cancel_gaussian (f : ℝ → ℝ) (hf : Differentiable ℝ f) :
    nativePlaneDerivative (fun x => Real.exp (x ^ 2 / 4) * f x) =
      fun x => Real.exp (x ^ 2 / 4) * deriv f x := by
  funext x
  have hd := ((((hasDerivAt_id' x).pow 2).div_const 4).exp).mul (hf x).hasDerivAt
  change HasDerivAt (fun t => Real.exp (t ^ 2 / 4) * f t) _ x at hd
  unfold nativePlaneDerivative
  rw [hd.deriv]
  simp only [Pi.pow_apply]
  ring

/-- On the radius-five bands the tilt lies below the cap, including
at both ends of the interval of offsets. -/
theorem native_gaussian_lift : nativeGaussianLiftContract := by
  unfold nativeGaussianLiftContract
  intro D
  constructor
  · intro A ha hc hp f
    have hd := contDiff_infty_iff_deriv.mp ha
    have h := cancel_gaussian A hd.1
    have h' := cancel_gaussian (deriv A) (hd.2.differentiable (by simp))
    have h₁ : HasCompactSupport f := hc.mul_left (f := fun x => Real.exp (x ^ 2 / 4))
    refine ⟨by unfold f; fun_prop, h₁, fun x => mul_nonneg (Real.exp_pos _).le (hp x), ?_⟩
    intro x
    unfold f D
    rw [h, h']
    exact ⟨rfl, rfl⟩
  intro L j x y r hj hx hy
  have hx' := (abs_le.mp hx).2
  have hsq := pow_le_pow_left₀ hj.1 hj.2 2
  have ht : j * x / 2 - j ^ 2 / 4 ≤ L ^ 2 / 4 + 3 * L := by
    linarith only [hsq, hj.1, hj.2, mul_le_mul_of_nonneg_left hx' hj.1]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at h₁ h₂
  rw [nativeCappedShift, min_eq_left (Real.exp_le_exp.mpr ht),
    ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith only [h₁, h₂]

end DifferentialGeometry.PDE.RicciFlow
end
