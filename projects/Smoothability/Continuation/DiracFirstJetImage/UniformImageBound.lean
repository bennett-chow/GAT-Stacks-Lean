import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Finite coordinate bounds assemble before any input section is chosen. -/
namespace Smoothability.DiracFirstJetImage

/-- A proved uniform bound can be evaluated along any actual map of inputs. -/
theorem exists_bound_comp {S T : Type*} (f N : T → ℝ)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, f t ≤ C * N t) (g : S → T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, f (g s) ≤ C * N (g s) := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun s => h (g s)⟩

/-- Specialize a uniform two-parameter estimate without moving its constant. -/
theorem exists_bound_specialize {S A : Type*} (f g : S → A → ℝ)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ s a, f s a ≤ C * g s a) (a : A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, f s a ≤ C * g s a := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun s => h s a⟩

/-- Two uniform bounds compose with the same intermediate quantity. -/
theorem exists_bound_trans {S : Type*} (f g h : S → ℝ)
    (hfg : ∃ A : ℝ, 0 ≤ A ∧ ∀ s, f s ≤ A * g s)
    (hgh : ∃ B : ℝ, 0 ≤ B ∧ ∀ s, g s ≤ B * h s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, f s ≤ C * h s := by
  obtain ⟨A, hA, hfg⟩ := hfg
  obtain ⟨B, hB, hgh⟩ := hgh
  refine ⟨A * B, mul_nonneg hA hB, ?_⟩
  intro s
  exact (hfg s).trans
    ((mul_le_mul_of_nonneg_left (hgh s) hA).trans_eq (mul_assoc A B _).symm)

/-- A genuine first-jet estimate, finite input coordinates and output derivative
control give one uniform graph bound. This lemma is only real norm arithmetic. -/
theorem exists_uniform_image_bound {S J : Type*} [Fintype J]
    (L U F : S → ℝ) (W : J → S → ℝ) (N M : S → ℝ) (hM : ∀ s, 0 ≤ M s)
    (hmain : ∃ B : ℝ, 0 ≤ B ∧ ∀ s, L s ≤ B * (U s + F s + ∑ j, W j s))
    (hU : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, U s ≤ C * N s)
    (hF : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, F s ≤ C * (N s + M s))
    (hW : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ s, W j s ≤ C * N s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s, L s ≤ B * (N s + M s) := by
  classical
  obtain ⟨B, hB, hmain⟩ := hmain
  obtain ⟨C₀, hC₀, hU⟩ := hU
  obtain ⟨C₁, hC₁, hF⟩ := hF
  choose C hC hW using hW
  have hsum : 0 ≤ ∑ j, C j := Finset.sum_nonneg (fun j _ => hC j)
  refine ⟨B * (C₀ + C₁ + ∑ j, C j),
    mul_nonneg hB (add_nonneg (add_nonneg hC₀ hC₁) hsum), ?_⟩
  intro s
  have hs : (∑ j, W j s) ≤ (∑ j, C j) * N s := by
    simpa only [Finset.sum_mul] using Finset.sum_le_sum (fun j _ => hW j s)
  have htotal : U s + F s + ∑ j, W j s ≤ (C₀ + C₁ + ∑ j, C j) * (N s + M s) := by
    have h := add_le_add (add_le_add (hU s) (hF s)) hs
    nlinarith [mul_nonneg (add_nonneg hC₀ hsum) (hM s)]
  exact (hmain s).trans
    ((mul_le_mul_of_nonneg_left htotal hB).trans_eq (mul_assoc B _ _).symm)
end Smoothability.DiracFirstJetImage
