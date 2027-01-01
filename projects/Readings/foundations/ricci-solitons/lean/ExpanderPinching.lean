/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Choosing the perturbation on an expanding three-manifold

Here x is the magnitude of the negative least curvature and U the perturbed
quantity. For small x and large potential F, the gain G in the drift estimate
is at least A F x √x, and (1+F)x is bounded below by e > 0. Choose a single
perturbation coefficient δ and a height M valid at every such point.

The final step uses the quotient drift and the cutoff minimum test. The
pointwise tensor equation, derivative estimate and the geometric construction
of the cutoff contact are inputs.
-/

open Real

namespace RicciFlow.Geometry.ExpanderPinching

/-- A height threshold after which the gain dominates B times x. -/
def Threshold (A e B N : ℝ) : Prop :=
  ∀ F x, N ≤ F → 0 < x → e ≤ (1 + F) * x → B ≤ A * F * √x

-- BEGIN READER threshold
theorem threshold {A e : ℝ} (ha : 0 < A) (he : 0 < e) (B R : ℝ) :
    ∃ N : ℝ, R ≤ N ∧ 1 ≤ N ∧ Threshold A e B N := by
  let N := max (max R 1) (2 * B ^ 2 / (A ^ 2 * e))
  have hr : R ≤ N := (le_max_left R 1).trans (le_max_left _ _)
  have h1 : 1 ≤ N := (le_max_right R 1).trans (le_max_left _ _)
  refine ⟨N, hr, h1, ?_⟩
  intro F x hf hx hfx
  have hf1 := h1.trans hf
  have hp : 0 < F := by linarith
  have h₂ : 2 * B ^ 2 ≤ F * (A ^ 2 * e) :=
    (div_le_iff₀ (by positivity)).mp ((le_max_right _ _).trans hf)
  have h₃ : e ≤ 2 * F * x := by nlinarith
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ F * A ^ 2 by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt hx.le]
  linarith
-- END READER threshold

/-- The local assumptions only apply where the perturbed quantity is negative.
D and G stand for (𝒟 + 1)U and the favorable derivative term, respectively. -/
structure Negative (A C e R δ F x U D G : ℝ) : Prop where
  sign : U < 0
  size : -U ≤ 2 * x
  floor : e ≤ (1 + F) * x
  nonneg : 0 ≤ G
  gain : x ≤ 2 → R ≤ F → A * F * x * √x ≤ G
  drift : D ≤ -4 * x ^ 2 + C * δ * (x + x ^ 2) - δ * G

variable {A C e R δ F x U D G N M : ℝ}

-- BEGIN READER parameters
theorem parameters (ha : 0 < A) (hc : 0 < C) (he : 0 < e) (R : ℝ)
    {d : ℝ} (hd : 0 < d) :
    ∃ N δ M : ℝ, R ≤ N ∧ 1 ≤ N ∧ Threshold A e (3 * C) N ∧
      0 < δ ∧ δ ≤ d ∧ C * δ ≤ 1 / 2 ∧ 3 * C * δ * (1 + N) ≤ e ∧
      N ≤ M ∧ Threshold A e (3 * C + 2 / δ) M := by
  obtain ⟨N, hr, hn, ht⟩ := threshold ha he (3 * C) R
  have hn' : 0 < 1 + N := by linarith
  let δ := min d (min (1 / (2 * C)) (e / (3 * C * (1 + N))))
  have hp : 0 < δ := by unfold δ; positivity
  have hq : δ ≤ 1 / (2 * C) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hs : δ ≤ e / (3 * C * (1 + N)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨M, hm, _, hu⟩ := threshold ha he (3 * C + 2 / δ) N
  refine ⟨N, δ, M, hr, hn, ht, hp, min_le_left _ _, ?_, ?_, hm, hu⟩
  · linarith [(le_div_iff₀ (by positivity)).mp hq]
  · linarith [(le_div_iff₀ (by positivity)).mp hs]
-- END READER parameters

private theorem small_error (hc : 0 < C) (hd : 0 < δ) (hx : 0 < x) (hs : x ≤ 2) :
    C * δ * (x + x ^ 2) ≤ 3 * C * δ * x := by
  have hp : x + x ^ 2 ≤ 3 * x := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hp (mul_pos hc hd).le]

-- BEGIN READER uniform_gain
theorem uniform_gain (hc : 0 < C) (hd : 0 < δ) (hR : R ≤ N) (hN : 1 ≤ N)
    (hδ : C * δ ≤ 1 / 2) (hs : 3 * C * δ * (1 + N) ≤ e)
    (hn : Threshold A e (3 * C) N) (hm : N ≤ M)
    (ht : Threshold A e (3 * C + 2 / δ) M)
    (h : Negative A C e R δ F x U D G) :
    D ≤ -2 * x ^ 2 ∧ (M ≤ F → D ≤ -2 * x ^ 2 + U) := by
  have hx : 0 < x := by linarith [h.sign, h.size]
  have hdg := mul_nonneg hd.le h.nonneg
  rcases le_total 2 x with hb | hb
  · have he := mul_le_mul_of_nonneg_right hδ (show 0 ≤ x + x ^ 2 by positivity)
    constructor
    · nlinarith [h.drift, sq_nonneg x]
    · intro _
      nlinarith [h.drift, h.size]
  have ha := small_error hc hd hx hb
  constructor
  · rcases le_total F N with hl | hl
    · have hxe : 3 * C * δ ≤ x := by
        apply le_of_mul_le_mul_right _ (show 0 < 1 + N by linarith)
        nlinarith [h.floor]
      linarith [mul_le_mul_of_nonneg_right hxe hx.le, h.drift, sq_nonneg x]
    have hg := h.gain hb (hR.trans hl)
    have h₁ := mul_le_mul_of_nonneg_right (hn F x hl hx h.floor) hx.le
    have h₂ : 3 * C * x ≤ G := by linarith
    linarith [mul_le_mul_of_nonneg_left h₂ hd.le, h.drift, sq_nonneg x]
  · intro hl
    have hg := h.gain hb (hR.trans (hm.trans hl))
    have h₁ := mul_le_mul_of_nonneg_right (ht F x hl hx h.floor) hx.le
    have h₂ : (3 * C + 2 / δ) * x ≤ G := by linarith
    have h₃ := mul_le_mul_of_nonneg_left h₂ hd.le
    rw [show δ * ((3 * C + 2 / δ) * x) = 3 * C * δ * x + 2 * x by field_simp] at h₃
    linarith [h.drift, h.size, sq_nonneg x]
-- END READER uniform_gain

/-- Denominator of the quotient and its image under 𝒟 + 1. -/
noncomputable def barrier (M F : ℝ) := exp (-F) + exp (-M) / 2

noncomputable def response (M F r : ℝ) := exp (-M) / 2 - (r + 1 / 2) * exp (-F)

-- BEGIN READER barrier_bounds
theorem barrier_bounds (M F : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    0 < exp (-M) / 2 ∧ exp (-M) / 2 ≤ barrier M F ∧
    response M F r ≤ barrier M F ∧ (F ≤ M → response M F r ≤ 0) := by
  unfold barrier response
  have hp := exp_pos (-F)
  have hq := mul_nonneg hr hp.le
  refine ⟨by positivity, by linarith, by linarith, fun h => ?_⟩
  linarith [exp_le_exp.mpr (neg_le_neg h)]
-- END READER barrier_bounds

/-- The quotient rule for q = U/B after adding the drift 2∇ log B. -/
noncomputable def modified (M F U D r : ℝ) :=
  (D - U / barrier M F * response M F r) / barrier M F

private theorem cancel {B E η : ℝ} (hp : 0 < η) (hb : η ≤ B) (hs : U < 0)
    (hu : -U ≤ 2 * x) (hD : D ≤ -2 * x ^ 2)
    (hE : E ≤ 0 ∨ E ≤ B ∧ D ≤ -2 * x ^ 2 + U) :
    (D - U / B * E) / B ≤ -(η / 2) * (U / B) ^ 2 := by
  have hB := hp.trans_le hb
  have hh : D - U / B * E ≤ -2 * x ^ 2 := by
    rcases hE with hE | ⟨hE, hd⟩
    · exact (sub_le_self _ (mul_nonneg_of_nonpos_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg hs.le hB.le) hE)).trans hD
    · have z := mul_le_mul_of_nonpos_left hE (div_nonpos_of_nonpos_of_nonneg hs.le hB.le)
      rw [div_mul_cancel₀ _ hB.ne'] at z
      linarith
  have hu₂ : U ^ 2 ≤ 4 * x ^ 2 := by nlinarith
  calc
    _ ≤ (-U ^ 2 / 2) / B := div_le_div_of_nonneg_right (by linarith) hB.le
    _ = -(B / 2) * (U / B) ^ 2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

-- BEGIN READER quotient_bound
theorem quotient_bound {r : ℝ} (hr : 0 ≤ r) (hs : U < 0) (hu : -U ≤ 2 * x)
    (hD : D ≤ -2 * x ^ 2) (hfar : M ≤ F → D ≤ -2 * x ^ 2 + U) :
    modified M F U D r ≤ -(exp (-M) / 2 / 2) * (U / barrier M F) ^ 2 := by
  obtain ⟨hp, hb, h₁, h₂⟩ := barrier_bounds M F hr
  exact cancel hp hb hs hu hD ((le_total F M).imp h₂ fun h => ⟨h₁, hfar h⟩)
-- END READER quotient_bound

variable {P : Type*}

/-- At the cutoff minimum write z = hLh - 3|∇h|². The proposed point p
lies where h equals one. T is the modified drift on the upper support. -/
def Contacts (q T : P → ℝ) : Prop :=
  ∀ p, q p < 0 → ∀ ε : ℝ, 0 < ε → ∃ (y : P) (h z : ℝ),
    h ^ 2 * q y ≤ q p ∧ -ε ≤ z ∧ 0 ≤ h ^ 2 * T y + 2 * z * q y

-- BEGIN READER minimum
theorem minimum {q T : P → ℝ} {c : ℝ} (hc : 0 < c) (ct : Contacts q T)
    (neg : ∀ p, q p < 0 → T p ≤ -c * q p ^ 2) (p : P) : 0 ≤ q p := by
  by_contra! h
  obtain ⟨y, h₁, z, hy, hz, hm⟩ :=
    ct p h (c * -q p / 4) (div_pos (mul_pos hc (neg_pos.mpr h)) (by norm_num))
  have hn : q y < 0 := by
    by_contra! hn
    exact (not_le.mpr (hy.trans_lt h)) (mul_nonneg (sq_nonneg h₁) hn)
  have hd := mul_le_mul_of_nonneg_left (neg y hn) (sq_nonneg h₁)
  have he := mul_le_mul_of_nonpos_right hz hn.le
  have ha := mul_le_mul_of_nonpos_right hy (mul_neg_of_pos_of_neg hc hn).le
  linarith [mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hc h) hn]
-- END READER minimum

-- BEGIN READER perturbed
theorem perturbed (ha : 0 < A) (hc : 0 < C) (he : 0 < e) {d : ℝ} (hd : 0 < d)
    (R : ℝ) (F r x G W H Z : P → ℝ) (D : ℝ → P → ℝ) (hr : ∀ p, 0 ≤ r p)
    (hZ : ∀ p, 0 ≤ Z p)
    (estimate : ∀ δ, 0 < δ → δ ≤ d → ∀ p, W p + H p - δ * Z p < 0 →
      Negative A C e R δ (F p) (x p) (W p + H p - δ * Z p) (D δ p) (G p))
    (test : ∀ δ, 0 < δ → δ ≤ d → ∀ M, Contacts
      (fun p => (W p + H p - δ * Z p) / barrier M (F p))
      (fun p => modified M (F p) (W p + H p - δ * Z p) (D δ p) (r p))) :
    ∀ p, 0 ≤ W p + H p := by
  obtain ⟨N, δ, M, hR, hN, hn, hp, hδ, hu, hs, hm, ht⟩ := parameters ha hc he R hd
  have nonneg := minimum (show 0 < exp (-M) / 2 / 2 by positivity) (test δ hp hδ M)
  have all : ∀ p, 0 ≤ (W p + H p - δ * Z p) / barrier M (F p) := by
    apply nonneg
    intro p h
    have hB : 0 < barrier M (F p) := by unfold barrier; positivity
    have hn' : W p + H p - δ * Z p < 0 := by
      simpa using (div_lt_iff₀ hB).mp h
    have h1 := estimate δ hp hδ p hn'
    obtain ⟨h2, h3⟩ := uniform_gain hc hp hR hN hu hs hn hm ht h1
    exact quotient_bound (hr p) hn' h1.size h2 h3
  intro p
  have hB : 0 < barrier M (F p) := by unfold barrier; positivity
  have h' : 0 ≤ W p + H p - δ * Z p := by simpa using (le_div_iff₀ hB).mp (all p)
  exact (mul_nonneg hp.le (hZ p)).trans (sub_nonneg.mp h')
-- END READER perturbed

end RicciFlow.Geometry.ExpanderPinching
