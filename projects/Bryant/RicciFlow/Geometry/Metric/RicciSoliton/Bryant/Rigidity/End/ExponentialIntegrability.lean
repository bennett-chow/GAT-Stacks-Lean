/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Integrability of an exponential error on a polynomial-volume exhaustion

The ordinary divergence flux uses integrability on the whole soliton. Exponential uniform
decay and polynomial sublevel-volume growth imply this hypothesis by summing unit shells.
-/

open Filter Set MeasureTheory Topology

namespace BryantBlueprint

variable {X E : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E]

/-- Polynomial growth of compact sublevels makes every continuous exponentially decaying
function integrable. The potential may have critical values on any finite collection
of the unit shells. -/
theorem integrable_of_exp_decay_of_polynomial_volume (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (f : X → ℝ) (u : X → E) (hf : Continuous f) (hu : Continuous u)
    (hf0 : ∀ x, 0 ≤ f x) (hc : ∀ t : ℝ, IsCompact {x : X | f x ≤ t})
    {b C K S : ℝ} (hb : 0 < b) (hC : 0 ≤ C) (hK : 0 ≤ K) (D : ℕ)
    (hvol : ∀ᶠ n : ℕ in atTop, μ.real {x : X | f x ≤ n + 1} ≤ K * (n + 1 : ℝ) ^ D)
    (hdecay : ∀ x, S ≤ f x → ‖u x‖ ≤ C * Real.exp (-b * f x)) :
    Integrable u μ := by
  let A (n : ℕ) := {x : X | (n : ℝ) ≤ f x ∧ f x ≤ n + 1}
  have hAc (n : ℕ) : IsCompact (A n) :=
    (hc (n + 1)).of_isClosed_subset
      ((isClosed_le continuous_const hf).inter (isClosed_le hf continuous_const))
      (fun _ hx => hx.2)
  have hcover : ⋃ n, A n = univ := by
    apply eq_univ_of_forall
    intro x
    apply mem_iUnion.mpr
    exact ⟨⌊f x⌋₊, Nat.floor_le (hf0 x), (Nat.lt_floor_add_one _).le⟩
  rw [← integrableOn_univ, ← hcover]
  apply integrableOn_iUnion_of_summable_integral_norm
    (fun n => hu.continuousOn.integrableOn_compact (hAc n))
  let L := C * K * 2 ^ D
  have hsum := (Real.summable_pow_mul_exp_neg_nat_mul D hb).mul_left L
  apply Summable.of_norm_bounded_eventually hsum
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hvol, tendsto_natCast_atTop_atTop.eventually_ge_atTop S,
    eventually_ge_atTop (1 : ℕ)] with n hn hs hn1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hAvol : μ.real (A n) ≤ K * (2 * n) ^ D := by
    calc
      μ.real (A n) ≤ μ.real {x : X | f x ≤ n + 1} :=
        measureReal_mono (fun _ hx => hx.2) (hc (n + 1)).measure_lt_top.ne
      _ ≤ K * (n + 1) ^ D := hn
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) D) hK
  have hbound (x : X) (hx : x ∈ A n) : ‖u x‖ ≤ C * Real.exp (-b * n) :=
    (hdecay x (hs.trans hx.1)).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx.1 (neg_nonpos.mpr hb.le))) hC)
  have h := norm_setIntegral_le_of_norm_le_const (μ := μ) (f := fun x => ‖u x‖)
    (hAc n).measure_lt_top (fun x hx => by simpa only [norm_norm] using hbound x hx)
  calc
    _ ≤ C * Real.exp (-b * n) * μ.real (A n) := h
    _ ≤ C * Real.exp (-b * n) * (K * (2 * n) ^ D) :=
      mul_le_mul_of_nonneg_left hAvol (mul_nonneg hC (Real.exp_nonneg _))
    _ = _ := by simp [L, mul_pow]; ring

end BryantBlueprint
