/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Integrating polynomial tails on soliton sublevels

For the final step of Law, *On steady and expanding Ricci solitons with
asymptotic symmetries*, Lemma 3.7, the exponential weight has already been
cancelled by the barrier. Summation over unit potential shells suffices for
every integer decay power at least two larger than the volume-growth power.
The argument applies to the Riemannian volume on either a manifold or an orbifold.
-/

open Filter Set MeasureTheory Topology

namespace BryantBlueprint

variable {X E : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E]

/-- A continuous integrand with inverse-power decay is integrable under a polynomial
bound on the volumes of the compact sublevels of the same nonnegative exhaustion. -/
theorem integrable_of_inverse_power_of_sublevel_volume
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] {f : X → ℝ} {u : X → E}
    (hf : Continuous f) (hu : Continuous u) (hf₀ : ∀ x, 0 ≤ f x)
    (hc : ∀ t : ℝ, IsCompact {x : X | f x ≤ t}) {D N : ℕ} (hN : D + 2 ≤ N)
    {K C S : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hvol : ∀ᶠ n : ℕ in atTop, μ.real {x | f x ≤ n + 1} ≤ K * (n + 1 : ℝ) ^ D)
    (hdecay : ∀ x, S ≤ f x → f x ^ N * ‖u x‖ ≤ C) :
    Integrable u μ := by
  let A (n : ℕ) := {x : X | (n : ℝ) ≤ f x ∧ f x ≤ n + 1}
  have hAc (n : ℕ) : IsCompact (A n) :=
    (hc (n + 1)).of_isClosed_subset
      ((isClosed_le continuous_const hf).inter (isClosed_le hf continuous_const))
      (fun _ hx => hx.2)
  have hcover : ⋃ n, A n = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨⌊f x⌋₊, Nat.floor_le (hf₀ x), (Nat.lt_floor_add_one _).le⟩
  rw [← integrableOn_univ, ← hcover]
  apply integrableOn_iUnion_of_summable_integral_norm
    (fun n => hu.continuousOn.integrableOn_compact (hAc n))
  have hsum := (Real.summable_nat_pow_inv.mpr (show 1 < 2 by decide)).mul_left
    (C * K * (2 : ℝ) ^ D)
  apply Summable.of_norm_bounded_eventually hsum
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hvol, tendsto_natCast_atTop_atTop.eventually_ge_atTop S,
    eventually_ge_atTop (1 : ℕ)] with n hn hs hn₁
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn'
  have hvolume : μ.real (A n) ≤ K * (2 * n) ^ D :=
    (measureReal_mono (fun _ hx => hx.2) (hc (n + 1)).measure_lt_top.ne).trans
      (hn.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (show (n : ℝ) + 1 ≤ 2 * n by linarith) D) hK))
  have hbound (x : X) (hx : x ∈ A n) : ‖u x‖ ≤ C / (n : ℝ) ^ (D + 2) := by
    apply (le_div_iff₀ (pow_pos hn₀ _)).mpr
    rw [mul_comm]
    apply le_trans _ (hdecay x (hs.trans hx.1))
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hn₀.le hx.1 _).trans
      (pow_le_pow_right₀ (hn'.trans hx.1) hN)) (norm_nonneg _)
  have hb := norm_setIntegral_le_of_norm_le_const (μ := μ) (f := fun x => ‖u x‖)
    (hAc n).measure_lt_top (fun x hx => by simpa only [norm_norm] using hbound x hx)
  calc
    _ ≤ C / (n : ℝ) ^ (D + 2) * μ.real (A n) := hb
    _ ≤ C / (n : ℝ) ^ (D + 2) * (K * (2 * n) ^ D) :=
      mul_le_mul_of_nonneg_left hvolume (div_nonneg hC (pow_pos hn₀ _).le)
    _ = _ := by rw [pow_add, mul_pow]; field_simp [hn₀.ne']

/-- Cancellation of the increasing soliton weight against the exponential
barrier reduces the integral to the polynomial shell estimate. -/
theorem integrable_exp_mul_of_polynomial_exp_bound
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] {f q : X → ℝ}
    (hf : Continuous f) (hq : Continuous q) (hf₀ : ∀ x, 0 ≤ f x) (hq₀ : ∀ x, 0 ≤ q x)
    (hc : ∀ t : ℝ, IsCompact {x : X | f x ≤ t}) {D N : ℕ} (hN : D + 2 ≤ N)
    {K C S : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hvol : ∀ᶠ n : ℕ in atTop, μ.real {x | f x ≤ n + 1} ≤ K * (n + 1 : ℝ) ^ D)
    (hb : ∀ x, S ≤ f x → f x ^ N * q x ≤ C * Real.exp (-f x)) :
    Integrable (fun x => Real.exp (f x) * q x) μ := by
  apply integrable_of_inverse_power_of_sublevel_volume μ hf (hf.rexp.mul hq) hf₀ hc hN hK hC
    hvol (S := S)
  intro x hx
  have ht := mul_le_mul_of_nonneg_right (hb x hx) (Real.exp_pos (f x)).le
  rw [mul_assoc C, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at ht
  change f x ^ N * ‖Real.exp (f x) * q x‖ ≤ C
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hq₀ x))]
  simpa only [mul_assoc, mul_comm (q x)] using ht

end BryantBlueprint
