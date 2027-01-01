/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Heat entropy on covers

The comparison uses an invariant family of posterior laws. These results verify
the exchange of the two source labels on a finite group, the projection formula
for the derivative, transfer from one fixed dilation to smaller scales and
iteration of a single scale improvement. The geometric and statistical limit
arguments supplying their hypotheses are in the mathematical text.
-/

noncomputable section

namespace RicciFlow.Bamler.DeckProfiles

open Filter MeasureTheory Real
open scoped Topology

/-- Summing a pair law over a finite group and the observation positions
is unchanged by exchanging the marked source. -/
-- BEGIN READER source_exchange
theorem source_exchange {G : Type*} [Group G] [Fintype G] (u : G → ℝ)
    (φ : ℝ → ℝ → ℝ) :
    (∑ g : G, ∑ z : G, u z * u (g⁻¹ * z) * φ (u z) (u (g⁻¹ * z))) =
      ∑ g : G, ∑ z : G, u z * u (g⁻¹ * z) * φ (u (g⁻¹ * z)) (u z) := by
  apply Fintype.sum_equiv (Equiv.inv G)
  intro g
  apply Fintype.sum_equiv (Equiv.mulLeft g⁻¹)
  intro z
  simp only [Equiv.inv_apply, Equiv.coe_mulLeft, inv_inv, mul_inv_cancel_left]
  rw [mul_comm (u z)]
-- END READER source_exchange

/-- The logarithmic sum over sheets recovers the centered log weight. -/
-- BEGIN READER log_sum_formula
theorem log_sum_formula {m w S : ℝ} (hm : 0 < m) (hw : 0 < w)
    (hs : S * (w * m) = 1) : log S = -log w - log m := by
  have hh : S = 1 / (w * m) := (eq_div_iff (mul_pos hw hm).ne').mpr hs
  rw [hh, Real.log_div one_ne_zero (mul_pos hw hm).ne', log_one,
    Real.log_mul hw.ne' hm.ne']
  ring
-- END READER log_sum_formula

/-- The second moment required to pass from convergence in law to
convergence of mean log weights. -/
-- BEGIN READER centered_shift_bound
theorem centered_shift_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (u : X → ℝ) (b C K : ℝ)
    (hi : Integrable (fun x => u x ^ 2) μ)
    (hv : ∫ x, u x ^ 2 ∂μ ≤ K) (hb : b ^ 2 ≤ C) :
    ∫ x, (u x + b) ^ 2 ∂μ ≤ 2 * K + 2 * C := by
  have h1 : Integrable (fun x => 2 * u x ^ 2) μ := hi.const_mul 2
  have h2 : Integrable (fun _ => 2 * C) μ := integrable_const _
  have h3 : Integrable (fun x => 2 * u x ^ 2 + 2 * C) μ := h1.add h2
  calc
    _ ≤ ∫ x, 2 * u x ^ 2 + 2 * C ∂μ := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) h3
      filter_upwards with x
      nlinarith [sq_nonneg (u x - b)]
    _ ≤ _ := by
      rw [integral_add h1 h2, integral_const_mul, integral_const]
      simp
      linarith
-- END READER centered_shift_bound

/-- The mean of a symmetric integrable variable is zero. -/
-- BEGIN READER exchange_mean
theorem exchange_mean {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : X → ℝ) (hs : (∫ x, p x ∂μ) = ∫ x, -p x ∂μ) :
    ∫ x, p x ∂μ = 0 := by
  rw [integral_neg] at hs
  linarith
-- END READER exchange_mean

/-- Three expressions for the logarithmic derivative. Here M is
the average posterior second moment, U the average squared posterior mean
and V the average squared displacement of that mean from the observation. -/
-- BEGIN READER slope_identity
theorem slope_identity {M U V J θ k P : ℝ} (hθ : 0 < θ)
    (hsym : 2 * J = M) (hibp : J = M - U)
    (hexp : V = k * θ / 2 - 2 * J + U)
    (hd : P = (M - J) / θ) :
    P = M / (2 * θ) ∧ P = (M - U) / θ ∧ P = k / 2 - V / θ := by
  rw [hd]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> linarith
-- END READER slope_identity

/-- Dimension bounds for the slope from its two nonnegative representations. -/
-- BEGIN READER slope_bounds
theorem slope_bounds {M V θ k P : ℝ} (hθ : 0 < θ) (hm : 0 ≤ M) (hv : 0 ≤ V)
    (hl : P = M / (2 * θ)) (hu : P = k / 2 - V / θ) :
    0 ≤ P ∧ P ≤ k / 2 := by
  constructor
  · rw [hl]
    exact div_nonneg hm (by positivity)
  · rw [hu]
    exact sub_le_self _ (div_nonneg hv hθ.le)
-- END READER slope_bounds

/-- The defect from the upper slope bound vanishes precisely at zero
integrated squared error. -/
-- BEGIN READER upper_slope_equality
theorem upper_slope_equality {V θ k P : ℝ} (hθ : 0 < θ)
    (hu : P = k / 2 - V / θ) : P = k / 2 ↔ V = 0 := by
  rw [hu, sub_eq_self, div_eq_zero_iff, or_iff_left hθ.ne']
-- END READER upper_slope_equality

/-- If the derivative in log scale is periodic and has a limit at minus
infinity, it equals that limit everywhere. -/
-- BEGIN READER periodic_limit
theorem periodic_limit (f : ℝ → ℝ) {p D : ℝ} (hp : 0 < p)
    (hper : ∀ x, f (x + p) = f x) (hlim : Tendsto f atBot (𝓝 D)) (x : ℝ) :
    f x = D := by
  have he (n : ℕ) : f (x - n * p) = f x := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [← hper (x - (↑(k + 1 : ℕ)) * p)]
      push_cast
      rw [show x - (k + 1 : ℝ) * p + p = x - k * p by ring, ih]
  have hto : Tendsto (fun n : ℕ => x - n * p) atTop atBot := by
    refine tendsto_atBot.2 fun y => ?_
    have ht : Tendsto (fun n : ℕ => (n : ℝ) * p) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hp
    filter_upwards [ht.eventually (eventually_ge_atTop (x - y))] with n hn
    change x - y ≤ ↑n * p at hn
    linarith
  have hd : Tendsto (fun n : ℕ => f (x - n * p)) atTop (𝓝 D) := hlim.comp hto
  simp_rw [he] at hd
  exact tendsto_nhds_unique tendsto_const_nhds hd
-- END READER periodic_limit

/-- A fixed increment of a differentiable function gives a periodic derivative. -/
-- BEGIN READER derivative_periodic
theorem derivative_periodic (f u : ℝ → ℝ) {p a : ℝ}
    (hf : ∀ x, HasDerivAt f (u x) x) (hadd : ∀ x, f (x + p) = f x + a)
    (x : ℝ) : u (x + p) = u x := by
  have hd : HasDerivAt (fun y => f (y + p)) (u (x + p) * 1) x :=
    (hf (x + p)).comp x ((hasDerivAt_id' x).add_const p)
  have he : (fun y => f (y + p)) = fun y => f y + a := funext hadd
  rw [he, mul_one] at hd
  exact hd.unique ((hf x).add_const a)
-- END READER derivative_periodic

/-- Constancy of the profile slope from just one increment and the
tangent slope. -/
-- BEGIN READER one_increment
theorem one_increment (f u : ℝ → ℝ) {p a D : ℝ} (hp : 0 < p)
    (hf : ∀ x, HasDerivAt f (u x) x) (hadd : ∀ x, f (x + p) = f x + a)
    (hlim : Tendsto u atBot (𝓝 D)) (x : ℝ) : u x = D := by
  exact periodic_limit u hp (derivative_periodic f u hf hadd) hlim x
-- END READER one_increment

/-- Identify the constant increment without evaluating an integral. -/
-- BEGIN READER increment_value
theorem increment_value (f : ℝ → ℝ) {p a D : ℝ}
    (hf : ∀ x, HasDerivAt f D x) (hadd : f p = f 0 + a) : a = D * p := by
  have hd (x : ℝ) : HasDerivAt (fun t => f t - D * t) 0 x := by
    have h := (hf x).sub ((hasDerivAt_id' x).const_mul D)
    rw [mul_one, sub_self] at h
    exact h
  have hc := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) p 0
  linarith
-- END READER increment_value

/-- The loss from the largest possible increment is the sum of two
nonnegative changes. -/
-- BEGIN READER shortfall
theorem shortfall {N₀ N₁ H₀ H₁ L E₀ E₁ : ℝ}
    (h₁ : N₁ ≤ N₀) (h₂ : H₀ ≤ H₁)
    (he : E₁ - E₀ = L + (N₁ - N₀) - (H₁ - H₀)) :
    N₀ - N₁ ≤ L - (E₁ - E₀) ∧ H₁ - H₀ ≤ L - (E₁ - E₀) := by
  constructor <;> linarith
-- END READER shortfall

/-- A two-sided one-scale comparison transfers an improvement in a
covering count to an improvement in the entropy increment. -/
-- BEGIN READER packing_increment
theorem packing_increment {A B X Y M U : ℝ} (hM : 0 < M) (hu : 0 < U)
    (h₀ : A ≤ M * exp X) (h₁ : exp Y ≤ M * B) (hp : B ≤ U * A) :
    Y - X ≤ log (M ^ 2 * U) := by
  apply (exp_le_exp).mp
  rw [exp_sub, exp_log (by positivity), div_le_iff₀ (exp_pos X)]
  calc
    _ ≤ M * B := h₁
    _ ≤ M * (U * (M * exp X)) :=
      mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left h₀ hu.le)) hM.le
    _ = _ := by ring
-- END READER packing_increment

/-- Iteration of a fixed logarithmic increment bound on geometric scales. -/
-- BEGIN READER iterate_bound
theorem iterate_bound (E : ℝ → ℝ) (h b C : ℝ)
    (hi : ∀ m : ℕ, E (b * (b ^ m * h)) - E (b ^ m * h) ≤ C) (m : ℕ) :
    E (b ^ m * h) ≤ E h + m * C := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc]
    push_cast
    linarith [hi m]
-- END READER iterate_bound

end RicciFlow.Bamler.DeckProfiles
