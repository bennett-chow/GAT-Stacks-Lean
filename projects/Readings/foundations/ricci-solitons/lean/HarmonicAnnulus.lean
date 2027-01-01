/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A change of length on an annulus

We isolate the quantitative part of the two-cap argument. The Dirichlet
problem, coarea and the two energy inequalities, and the second variation
formula for geodesics are inputs from geometry and analysis.
-/

open Filter Topology Real

namespace RicciFlow.Geometry.HarmonicAnnulus

-- BEGIN READER rise
theorem rise {a A B r I m : ℝ} (ha : 0 < a) (hA : 0 < A) (hB : 0 < B)
    (hr : 0 < r) (coarea : a ^ 2 ≤ A * r * I) (test : I ^ 2 ≤ m * I * (B / r)) :
    a ^ 2 / (A * B) ≤ m := by
  have hI : 0 < I := pos_of_mul_pos_right ((sq_pos_of_pos ha).trans_le coarea)
    (by positivity)
  have h : I ≤ m * (B / r) := by
    apply le_of_mul_le_mul_left _ hI
    linarith only [test]
  have hk : r * I ≤ m * B := by
    rw [← mul_div_assoc, le_div_iff₀ hr] at h
    simpa [mul_comm] using h
  apply (div_le_iff₀ (by positivity : 0 < A * B)).mpr
  linarith only [coarea, mul_le_mul_of_nonneg_left hk hA.le]
-- END READER rise

-- BEGIN READER minimum_bound
theorem minimum_bound {a A B : ℝ} {r I m l : ℕ → ℝ}
    (ha : 0 < a) (hA : 0 < A) (hB : 0 < B)
    (control : ∀ᶠ j in atTop, 0 < r j ∧ a ^ 2 ≤ A * r j * I j ∧
      I j ^ 2 ≤ m j * I j * (B / r j))
    (oscillation : Tendsto (fun j => m j - l j) atTop (𝓝 0)) :
    ∀ᶠ j in atTop, a ^ 2 / (A * B) / 2 ≤ l j := by
  have hp : 0 < a ^ 2 / (A * B) / 2 := by positivity
  filter_upwards [control, oscillation.eventually (gt_mem_nhds hp)] with j h h'
  have hu := rise ha hA hB h.1 h.2.1 h.2.2
  change m j - l j < _ at h'
  linarith only [hu, h']
-- END READER minimum_bound

-- BEGIN READER bochner_cross
theorem bochner_cross (χ p b s : ℝ) :
    -2 * χ ^ 2 * b ^ 2 - 8 * p ^ 2 * s ^ 2 ≤ -8 * χ * p * b * s := by
  linarith only [sq_nonneg (χ * b - 2 * p * s)]
-- END READER bochner_cross

-- BEGIN READER bochner_maximum
theorem bochner_maximum {χ p b s l : ℝ} (hl : 0 < l) (cut : p ^ 2 ≤ 4 / l ^ 2)
    (atMax : 2 * χ ^ 2 * b ^ 2 - 8 * χ * p * b * s -
      8 / l ^ 2 * s ^ 2 + 60 / l ^ 2 * s ^ 2 ≤ 0) : s = 0 := by
  have h := mul_le_mul_of_nonneg_right cut (sq_nonneg s)
  have g := bochner_cross χ p b s
  have h0 : (20 / l ^ 2) * s ^ 2 ≤ 0 := by
    rw [div_eq_mul_inv] at h
    simp only [div_eq_mul_inv] at atMax ⊢
    linarith only [atMax, g, h]
  by_contra hne
  exact (not_lt.mpr h0) (by positivity)
-- END READER bochner_maximum

-- BEGIN READER variation
theorem variation {f : ℝ → ℝ} {κ : ℝ}
    (hd : Differentiable ℝ f) (hκ : 0 < κ)
    (second : HasDerivAt (deriv f) (-κ) 0) : ¬ IsLocalMin f 0 := by
  intro hmin
  have hneg := eventually_nhdsWithin_iff.mp
    (second.tendsto_slope_zero.eventually (gt_mem_nhds (neg_lt_zero.mpr hκ)))
  obtain ⟨l, u, hu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hneg.and hmin)
  obtain ⟨t, ht, htu⟩ := exists_between hu.2
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f (deriv f) ht
    hd.continuous.continuousOn (fun x _ => (hd x).hasDerivAt)
  have hn := (hsub (a := c) ⟨hu.1.trans hc.1, hc.2.trans htu⟩).1 hc.1.ne'
  change c⁻¹ • (deriv f (0 + c) - deriv f 0) < (0 : ℝ) at hn
  rw [zero_add, hmin.deriv_eq_zero, sub_zero, smul_eq_mul, he] at hn
  have hft : f 0 ≤ f t := (hsub (a := t) ⟨hu.1.trans ht, htu⟩).2
  exact hn.not_ge (mul_nonneg (inv_nonneg.mpr hc.1.le)
    (div_nonneg (sub_nonneg.mpr hft) (sub_nonneg.mpr ht.le)))
-- END READER variation

-- BEGIN READER parameters
theorem parameters {H d α : ℝ} (hH : 0 < H) (hd : 0 < d) (hα : 0 < α) :
    ∃ τ : ℝ, 0 < τ ∧ exp τ < 2 ∧ H < exp (-τ) * (H + d) ∧
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ exp (-τ * α) * H < H - ε := by
  have hs : 1 < min 2 ((H + d) / H) := by
    rw [lt_min_iff, lt_div_iff₀ hH]
    constructor <;> linarith
  obtain ⟨b, hb, hbs⟩ := exists_between hs
  have hp : 0 < b := zero_lt_one.trans hb
  have ht := log_pos hb
  refine ⟨log b, ht, by rw [exp_log hp]; exact (lt_min_iff.mp hbs).1, ?_, ?_⟩
  · rw [exp_neg, exp_log hp, inv_mul_eq_div, lt_div_iff₀ hp]
    simpa [mul_comm] using (lt_div_iff₀ hH).mp (lt_min_iff.mp hbs).2
  have hf := mul_lt_mul_of_pos_right (exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) hα)) hH
  have hgap : 0 < min 1 (H - exp (-log b * α) * H) := by
    rw [lt_min_iff]
    exact ⟨zero_lt_one, by linarith⟩
  obtain ⟨ε, hε, he⟩ := exists_between hgap
  exact ⟨ε, hε, (lt_min_iff.mp he).1, by linarith only [(lt_min_iff.mp he).2]⟩
-- END READER parameters

-- BEGIN READER eventually_cheaper
theorem eventually_cheaper {H d α τ ε : ℝ} {m b : ℕ → ℝ}
    (hH : 0 < H) (hτ : 0 < τ) (hα : 0 < α) (ht : exp τ < 2)
    (first : exp (-τ * α) * H < H - ε)
    (last : H < exp (-τ) * (H + d))
    (hm : Tendsto m atTop (𝓝 H)) (hb : Tendsto b atTop (𝓝 0)) :
    ∀ᶠ j in atTop, exp (-τ * α) * m j < exp (-τ * b j) * (H - ε) ∧
      exp (-τ * α) * m j < exp (-τ) * (H + d) ∧
      exp τ * (exp (-τ * α) * m j) < 3 * H := by
  have hm' := hm.const_mul (exp (-τ * α))
  have hb' : Tendsto (fun j => exp (-τ * b j) * (H - ε)) atTop (𝓝 (H - ε)) := by
    simpa using ((Real.continuous_exp.tendsto _).comp (hb.const_mul (-τ))).mul_const (H - ε)
  have hmid : exp (-τ * α) * H < H := by
    simpa using mul_lt_mul_of_pos_right
      (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hτ) hα)) hH
  refine (hm'.eventually_lt hb' first).and
    ((hm'.eventually (gt_mem_nhds (hmid.trans last))).and ?_)
  have hcost : exp τ * (exp (-τ * α) * H) < 3 * H := by
    exact (mul_lt_mul_of_pos_left hmid (exp_pos τ)).trans
      (mul_lt_mul_of_pos_right (by linarith : exp τ < 3) hH)
  exact (hm'.const_mul (exp τ)).eventually (gt_mem_nhds hcost)
-- END READER eventually_cheaper

/-- A smooth length variation through the competitor x.
Only the lengths near zero have to come from actual competitors. -/
def Unstable {X : Type*} (L : X → ℝ) (x : X) : Prop :=
  ∃ (f : ℝ → ℝ) (κ : ℝ), Differentiable ℝ f ∧ 0 < κ ∧
    HasDerivAt (deriv f) (-κ) 0 ∧ f 0 = L x ∧
    ∀ᶠ t in 𝓝 (0 : ℝ), ∃ y, L y = f t

-- BEGIN READER exclude_minimum
theorem exclude_minimum {X : Type*} {L L₀ : X → ℝ} {touch₁ touch₂ : X → Prop}
    {H τ a b c : ℝ} (less₁ : c < a) (less₂ : c < b) (short : exp τ * c < 3 * H)
    (middle : ∃ x, L x ≤ c) (scale : ∀ x, L₀ x ≤ exp τ * L x)
    (collar₁ : ∀ x, L₀ x ≤ 3 * H → touch₁ x → a ≤ L x)
    (collar₂ : ∀ x, L₀ x ≤ 3 * H → touch₂ x → b ≤ L x)
    (interior : ∀ x, (∀ y, L x ≤ L y) → ¬ touch₁ x → ¬ touch₂ x → Unstable L x) :
    ¬ ∃ x, ∀ y, L x ≤ L y := by
  rintro ⟨x, hx⟩
  obtain ⟨z, hz⟩ := middle
  have hcost := (hx z).trans hz
  have hsmall := (scale x).trans
    ((mul_le_mul_of_nonneg_left hcost (exp_pos τ).le).trans short.le)
  have h₁ : ¬ touch₁ x := fun h => less₁.not_ge ((collar₁ x hsmall h).trans hcost)
  have h₂ : ¬ touch₂ x := fun h => less₂.not_ge ((collar₂ x hsmall h).trans hcost)
  obtain ⟨f, κ, hd, hκ, hder, h0, hv⟩ := interior x hx h₁ h₂
  apply variation hd hκ hder
  change ∀ᶠ t in 𝓝 (0 : ℝ), f 0 ≤ f t
  filter_upwards [hv] with t ht
  obtain ⟨y, hy⟩ := ht
  rw [h0, ← hy]
  exact hx y
-- END READER exclude_minimum

end RicciFlow.Geometry.HarmonicAnnulus
