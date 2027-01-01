/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.AmbientPower
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # Descending the adapted density

The quotient on the resolution need agree with the pulled back ratio
only almost everywhere. The resolution map need not be globally
injective. The two pushforward identities and the identification of the
quotient off the exceptional set are the geometric inputs.
-/

open Filter

namespace MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {V : Measure X} {q : X → Y} {σ θ : Measure Y}

/-- An explicit density in some real power strictly larger than one. -/
def HasHigherDensity (σ θ : Measure Y) : Prop :=
  ∃ (r : Y → ℝ) (p : ℝ), Measurable r ∧ (∀ y, 0 ≤ r y) ∧ 1 < p ∧
    Integrable (fun y => r y ^ p) θ ∧ σ = θ.withDensity (fun y => ENNReal.ofReal (r y))

/-- First pull the ratio back, then cancel the positive Jacobian. -/
theorem weighted_ratio_map {f J : X → ℝ} {r : Y → ℝ} (mq : Measurable q)
    (mj : Measurable J) (mr : Measurable r) (hj : ∀ᵐ x ∂V, 0 < J x)
    (pull : ∀ᵐ x ∂V, r (q x) = f x / J x) :
    (V.withDensity (fun x => ENNReal.ofReal (f x))).map q =
      ((V.withDensity (fun x => ENNReal.ofReal (J x))).map q).withDensity
        (fun y => ENNReal.ofReal (r y)) := by
  have upstairs : V.withDensity (fun x => ENNReal.ofReal (f x)) =
      (V.withDensity (fun x => ENNReal.ofReal (J x))).withDensity
        (fun x => ENNReal.ofReal (r (q x))) := by
    have comp : Measurable (fun x => r (q x)) := mr.comp mq
    rw [← withDensity_mul _ mj.ennreal_ofReal comp.ennreal_ofReal]
    apply withDensity_congr_ae
    filter_upwards [hj, pull] with x hx h
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul hx.le, h, mul_div_cancel₀ _ hx.ne']
  rw [upstairs]
  ext1 s hs
  rw [Measure.map_apply mq hs, withDensity_apply _ (mq hs), withDensity_apply _ hs,
    setLIntegral_map hs mr.ennreal_ofReal mq]

/-- Transfer the superlinear moment to the compact space in the
ambient volume. No bound on the multiplicity of the fibers is used. -/
theorem HasHigherDensity.of_resolution {p b : ℝ} {f J : X → ℝ} {r : Y → ℝ}
    (mq : Measurable q) (mf : Measurable f) (mj : Measurable J)
    (mr : Measurable r) (pos : ∀ y, 0 ≤ r y) (hp : 1 < p) (hb : 0 < b)
    (hf : ∀ᵐ x ∂V, 0 < f x) (hj : ∀ᵐ x ∂V, 0 < J x)
    (af : Integrable (fun x => f x ^ p) V) (aj : Integrable (fun x => J x ^ (-b)) V)
    (adapted : σ = (V.withDensity (fun x => ENNReal.ofReal (f x))).map q)
    (ambient : θ = (V.withDensity (fun x => ENNReal.ofReal (J x))).map q)
    (pull : ∀ᵐ x ∂V, r (q x) = f x / J x) : HasHigherDensity σ θ := by
  obtain ⟨ε, hε, int⟩ := integrable_ambient_ratio hp hb mf mj hf hj af aj
  rw [adapted, ambient]
  refine ⟨r, 1 + ε, mr, pos, by linarith, ?_, weighted_ratio_map mq mj mr hj pull⟩
  rw [integrable_map_measure (mr.pow_const _).aestronglyMeasurable mq.aemeasurable]
  apply int.congr
  filter_upwards [(withDensity_absolutelyContinuous V
    (fun x => ENNReal.ofReal (J x))).ae_le pull] with x h
  simp only [Function.comp_apply, h]

end MeasureTheory
