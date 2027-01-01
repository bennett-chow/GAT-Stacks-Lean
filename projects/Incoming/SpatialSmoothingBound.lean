/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu restart argument.
-/
import SpatialSmoothingContact

/-! # A uniform bound by comparison on the smooth compact space

Take the maximum of the difference in each order. The positive reference
factor cancels at both points. The common volume conversion factor also
allows the same argument on a product with a flat curve.
-/

open Set Real MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.ComplexDifferential
open scoped Manifold ContDiff

namespace MMPCheck

open FCapacityCanonicalApproximation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [CompactSpace M] [Nonempty M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

/-- Here r is the comparison potential, u the actual step and v the old
value. The bound accommodates a factor of two in both directions. -/
theorem spatial_step_bound (θ β : DifferentialForm II M 2) (r u : Sc)
    (hθ : IsReal11 θ) (hβ : IsReal11 β)
    (hθp : ∀ x, PosAt θ x) (hβp : ∀ x, PosAt β x)
    {ρ h c W B R : ℝ} {f v : M → ℝ} (hρ : 0 < ρ) (hh : 0 < h)
    (hc : 0 < c) (hf : ∀ x, 0 < f x) (hR : |log c| ≤ R)
    (hr : ∀ x, -W ≤ r x ∧ r x ≤ 0) (hv : ∀ x, |v x| ≤ B) :
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := M)
    let Ω := fun w : Sc => θ + manifoldDdc J w w.contMDiff
    (∀ x, PosAt (Ω r) x) → (∀ x, PosAt (Ω u) x) →
    (∀ x, c * f x / 2 ≤ ρ * volumeRatio (Ω r) β x ∧
      ρ * volumeRatio (Ω r) β x ≤ 2 * c * f x) →
    (∀ x, ρ * volumeRatio (Ω u) β x = exp ((u x - v x) / (2 * h)) * f x) →
    ∀ x, |u x| ≤ W + B + 2 * h * (R + log 2) := by
  intro J Ω hrp hup ref step x
  have pos : 0 < 2 * h := by positivity
  apply abs_le.mpr
  constructor
  · obtain ⟨y, hy, maxval⟩ :=
      spatial_smoothing_max θ β u r 1 le_rfl hθ hβ hθp hβp hup hrp
    rw [one_pow, one_mul] at hy
    have cmp := (ref y).1.trans (mul_le_mul_of_nonneg_left hy hρ.le)
    rw [step y] at cmp
    have low : c / 2 ≤ exp ((u y - v y) / (2 * h)) := by
      apply le_of_mul_le_mul_right _ (hf y)
      rw [div_mul_eq_mul_div]
      exact cmp
    have bound := log_le_log (by positivity) low
    rw [log_div hc.ne' (by norm_num), log_exp] at bound
    have height := (le_div_iff₀ pos).mp
      ((sub_le_sub (abs_le.mp hR).1 le_rfl).trans bound)
    linarith only [height, maxval x, (hr x).1, (hr y).2, (abs_le.mp (hv y)).1]
  obtain ⟨y, hy, maxval⟩ :=
    spatial_smoothing_max θ β r u 1 le_rfl hθ hβ hθp hβp hrp hup
  rw [one_pow, one_mul] at hy
  have cmp := (mul_le_mul_of_nonneg_left hy hρ.le).trans (ref y).2
  rw [step y] at cmp
  have high := le_of_mul_le_mul_right cmp (hf y)
  have bound := log_le_log (exp_pos _) high
  rw [log_exp, log_mul (by norm_num) hc.ne'] at bound
  have height := (div_le_iff₀ pos).mp (bound.trans (add_le_add le_rfl (abs_le.mp hR).2))
  linarith only [height, maxval x, (hr x).2, (hr y).1, (abs_le.mp (hv y)).2]

end MMPCheck
