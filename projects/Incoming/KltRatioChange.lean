/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the adapted measure in the incoming proof.
-/
import FrameChange
import KltFrameDensity

/-! # The adapted measure is independent of the rational top form

Do the cancellation in the function field, before specializing a unit
of the local ring at the regular point. Neither the numerator nor the
denominator of a rational expression is evaluated separately.
-/

noncomputable section

open Manifold CategoryTheory AlgebraicGeometry
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff

namespace MMPCheck

open Projective

/-- Both factors in the rational expression acquire the same multiplier. -/
theorem frame_coefficient_change {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (Q Q' : Module.Basis ι K V)
    (v : ι → V) (ℓ : ℕ) (d : K) :
    (Q'.det v)⁻¹ ^ ℓ / (Q.det Q' ^ ℓ * d) = (Q.det v)⁻¹ ^ ℓ / d := by
  rw [frame_det_change Q Q' v, mul_inv, inv_inv, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero ℓ (Q.isUnit_det Q').ne_zero)

attribute [local instance] ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

variable {X : Scheme.{0}} [IsIntegral X] [Algebra ℂ X.functionField]
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]

local notation "II" => 𝓘(ℝ, F)
local notation "Iₙ" => Fin (Module.finrank ℂ F)

/-- The same R works for the same reference metric, all germ representatives,
all nonsingular tuples and all Cartier charts through each regular point. -/
theorem klt_ratio_change (r : V → (Sℂ ⟶ X))
    (Q Q' : Module.Basis Iₙ X.functionField (KaehlerDifferential ℂ X.functionField))
    (E : Module.Basis Iₙ ℂ F) (ℓ : ℕ) (U : X → X.Opens) (d : X → X.functionField)
    (S : X → (Sℂ ⟶ X) → ℝ) (C : ℝ) (h : SmoothRiemannianMetric II V) (R : V → ℝ) :
    IsKltRatio r Q' E ℓ U (fun j => Q.det Q' ^ ℓ * d j) S C h R ↔
      IsKltRatio r Q E ℓ U d S C h R := by
  simp only [IsKltRatio, frame_coefficient_change]

end MMPCheck
end
