import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! Scalar arithmetic for the native supported H2 estimate. -/
namespace Smoothability.DiracH2SupportedGraph

/-- A uniform value and first-jet bound combines with supported reconstruction. -/
theorem bound_of_uniform_firstJets {J : Type*} [Fintype J]
    (T B N H V : ℝ) (W : J → ℝ) (hT : 0 ≤ T)
    (hrec : H ≤ T * (V + ∑ j, W j))
    (hV : V ≤ B * N) (hW : ∀ j, W j ≤ B * N) :
    H ≤ T * ((1 + Fintype.card J) * B) * N := by
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hW j)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  exact (hrec.trans (mul_le_mul_of_nonneg_left (add_le_add hV hsum) hT)).trans_eq
    (by ring)

/-- A graph estimate combines two coordinate bounds without changing their norm. -/
theorem bound_of_two_terms (P L T N H V W : ℝ) (hP : 0 ≤ P)
    (h : H ≤ P * (V + W)) (hV : V ≤ L * N) (hW : W ≤ T * N) :
    H ≤ (P * (L + T)) * N :=
  (h.trans (mul_le_mul_of_nonneg_left (add_le_add hV hW) hP)).trans_eq (by ring)

end Smoothability.DiracH2SupportedGraph
