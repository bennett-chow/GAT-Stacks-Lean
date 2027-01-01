/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Exterior derivative estimates for the Euclidean change of radius

The bounds are local on open sets. They do not impose differentiability on a chosen
extension of an end chart through its excluded compact core.
-/
open Set Filter
open scoped ContDiff Topology BigOperators
noncomputable section
namespace BryantBlueprint

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Polynomial bounds at every fixed derivative order outside compact radius ranges. -/
def PolynomialJetGrowth (f : E → F) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, ∀ᶠ x in comap (norm : E → ℝ) atTop,
    ∀ j ≤ n, ‖iteratedFDeriv ℝ j f x‖ ≤ ‖x‖ ^ m

/-- All Cartesian derivatives decay faster than any inverse power of Euclidean radius. -/
def RapidJetDecay (f : E → F) : Prop :=
  ∀ n N : ℕ, Tendsto (fun x => ‖x‖ ^ N * ‖iteratedFDeriv ℝ n f x‖)
    (comap (norm : E → ℝ) atTop) (𝓝 0)

/-- A Leibniz and chain-rule estimate for a weighted error in overlapping coordinate domains. -/
theorem norm_jet_mul_comp_le {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V)
    {f : E → F} {w : E → ℝ} {g : F → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hw : ContDiffOn ℝ ∞ w U) (hg : ContDiffOn ℝ ∞ g V) (hm : MapsTo f U V)
    {x : E} (hx : x ∈ U) (n : ℕ) {P ε D : ℝ} (hP : 0 ≤ P) (hε : 0 ≤ ε) (hD : 1 ≤ D)
    (hweight : ∀ j ≤ n, ‖iteratedFDeriv ℝ j w x‖ ≤ P)
    (houter : ∀ j ≤ n, ‖iteratedFDeriv ℝ j g (f x)‖ ≤ ε)
    (hchange : ∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j f x‖ ≤ D ^ j) :
    ‖iteratedFDeriv ℝ n (fun y => w y * g (f y)) x‖ ≤
    (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * ((n - j).factorial : ℝ)) *
      P * ε * D ^ n := by
  have hcomp (j : ℕ) (hj : j ≤ n) :
      ‖iteratedFDerivWithin ℝ j (g ∘ f) U x‖ ≤ j.factorial * ε * D ^ n := by
    apply (norm_iteratedFDerivWithin_comp_le hg hf (by simp : (j : ℕ∞ω) ≤ ∞)
      hV.uniqueDiffOn hU.uniqueDiffOn hm hx (C := ε) (D := D) ?_ ?_).trans
    · apply mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hj) (by positivity)
    · intro i hi
      rw [iteratedFDerivWithin_of_isOpen i hV (hm hx)]
      exact houter i (hi.trans hj)
    · intro i hi hin
      rw [iteratedFDerivWithin_of_isOpen i hU hx]
      exact hchange i hi (hin.trans hj)
  rw [← iteratedFDerivWithin_of_isOpen n hU hx]
  apply (norm_iteratedFDerivWithin_mul_le hw (hg.comp hf hm) hU.uniqueDiffOn hx
    (by simp : (n : ℕ∞ω) ≤ ∞)).trans
  simp only [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [iteratedFDerivWithin_of_isOpen i hU hx]
  have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hc : 0 ≤ (n.choose i : ℝ) := by positivity
  calc
    _ ≤ ((n.choose i : ℝ) * P) * (((n - i).factorial : ℝ) * ε * D ^ n) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hweight i hi') hc) (hcomp _ (Nat.sub_le n i))
        (norm_nonneg _) (mul_nonneg hc hP)
    _ = _ := by ring

/-- In a radial reparametrization, polynomial growth of the coordinate change and weights
preserves arbitrarily rapid decay if the original jets along the new points have that decay. -/
theorem rapidJetDecay_mul_comp {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V)
    (hU_tail : U ∈ comap (norm : E → ℝ) atTop) {f : E → F} {w : E → ℝ} {g : F → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hw : ContDiffOn ℝ ∞ w U) (hg : ContDiffOn ℝ ∞ g V)
    (hm : MapsTo f U V) (hF : PolynomialJetGrowth f) (hW : PolynomialJetGrowth w)
    (hG : ∀ n N : ℕ, ∀ᶠ x in comap (norm : E → ℝ) atTop,
      ∀ j ≤ n, ‖iteratedFDeriv ℝ j g (f x)‖ ≤ 1 / ‖x‖ ^ N) :
    RapidJetDecay (fun y => w y * g (f y)) := by
  intro n N
  obtain ⟨m, hm'⟩ := hW n
  obtain ⟨l, hl⟩ := hF n
  let K : ℝ := ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * ((n - j).factorial : ℝ)
  have hnorm : Tendsto (norm : E → ℝ) (comap norm atTop) atTop := tendsto_comap
  have hlim : Tendsto (fun x : E => K / ‖x‖) (comap norm atTop) (𝓝 0) := by
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hnorm).const_mul K
  apply squeeze_zero' (.of_forall fun _ => by positivity) _ hlim
  filter_upwards [hm', hl, hG n (N + m + l * n + 1), hU_tail,
    hnorm.eventually (eventually_ge_atTop (1 : ℝ))] with x hPx hFx hGx hx hx₁
  have hpos : 0 < ‖x‖ := zero_lt_one.trans_le hx₁
  have hD : 1 ≤ ‖x‖ ^ l := one_le_pow₀ hx₁
  have he := norm_jet_mul_comp_le hU hV hf hw hg hm hx n
    (pow_nonneg (norm_nonneg x) m) (by positivity : 0 ≤ 1 / ‖x‖ ^ (N + m + l * n + 1)) hD
    hPx hGx (fun j hj hjn => (hFx j hjn).trans (le_self_pow₀ hD (by omega)))
  apply (mul_le_mul_of_nonneg_left he (pow_nonneg (norm_nonneg x) N)).trans_eq
  change ‖x‖ ^ N * (K * ‖x‖ ^ m * _ * (‖x‖ ^ l) ^ n) = K / ‖x‖
  rw [← pow_mul]
  field_simp
  simp only [pow_add, pow_one]
  ring

end BryantBlueprint
