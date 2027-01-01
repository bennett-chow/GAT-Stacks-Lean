/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.WeightedSecondTimeDerivative

/-! # Full second weak jet preserving the supplied lower derivatives -/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

/-- Assemble the supplied derivative matrix into a full second jet of the same function. -/
def secondWeakJetAssemblyContract {n : ℕ}
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n)))
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (J : List (JetDirection n) → Lp ℝ 2 μ)
    (H : JetDirection n → JetDirection n → Lp ℝ 2 μ),
    HasProductWeakJet 1 μ Ω u J →
    (∀ e d, HasProductWeakDerivative μ Ω (H e d) (J [e]) d) →
    ∃ K : List (JetDirection n) → Lp ℝ 2 μ,
      HasProductWeakJet 2 μ Ω u K ∧
      (∀ z, z.length ≤ 1 → K z = J z) ∧
      (∀ d e, K [d, e] = H e d) ∧
      productJetNormSq 2 K ≤ C *
        (productJetNormSq 1 J + ∑ e, ∑ d, ‖H e d‖ ^ 2)

open private productJetNormSq_nonneg word_norm_sq_le_productJetNormSq from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

private def secondJet {n : ℕ} {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (J : List (JetDirection n) → Lp ℝ 2 μ)
    (H : JetDirection n → JetDirection n → Lp ℝ 2 μ) :
    List (JetDirection n) → Lp ℝ 2 μ
  | [] => J []
  | [d] => J [d]
  | d :: e :: _ => H e d

private lemma secondJet_lower {n : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (J : List (JetDirection n) → Lp ℝ 2 μ)
    (H : JetDirection n → JetDirection n → Lp ℝ 2 μ)
    (z : List (JetDirection n)) (hz : z.length ≤ 1) : secondJet J H z = J z := by
  cases z with
  | nil => rfl
  | cons d z =>
    have he : z = [] := List.length_eq_zero_iff.mp (by simpa using hz)
    subst z
    rfl

/-- A full second weak jet preserves the supplied lower jet and second derivative matrix. -/
theorem second_weak_jet_assembly {n : ℕ}
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n)))
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))) :
    secondWeakJetAssemblyContract μ Ω := by
  classical
  let C : ℝ := ∑ k ∈ Finset.range 3, (Fintype.card (Fin k → JetDirection n) : ℝ)
  refine ⟨C, Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _, ?_⟩
  intro u J H hJ hH
  refine ⟨secondJet J H, ⟨hJ.1, ?_⟩, secondJet_lower J H, fun _ _ => rfl, ?_⟩
  · intro z hz d
    cases z with
    | nil => exact hJ.2 [] (by simp) d
    | cons e z =>
      have he : z = [] := List.length_eq_zero_iff.mp (by simpa using hz)
      subst z
      exact hH e d
  · have hs : 0 ≤ ∑ e, ∑ d, ‖H e d‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hn (z) : ‖secondJet J H z‖ ^ 2 ≤
        productJetNormSq 1 J + ∑ e, ∑ d, ‖H e d‖ ^ 2 := by
      cases z with
      | nil =>
        exact (word_norm_sq_le_productJetNormSq J [] (by simp)).trans (le_add_of_nonneg_right hs)
      | cons d z =>
        cases z with
        | nil =>
          exact (word_norm_sq_le_productJetNormSq J [d] (by simp)).trans
            (le_add_of_nonneg_right hs)
        | cons e z =>
          have hd := Finset.single_le_sum (f := fun d => ‖H e d‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ d)
          have he := Finset.single_le_sum (f := fun e => ∑ d, ‖H e d‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ e)
          exact (hd.trans he).trans (le_add_of_nonneg_left (productJetNormSq_nonneg 1 J))
    have h := Finset.sum_le_sum (s := Finset.range 3)
      (fun k _ => Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k → JetDirection n)))
        (fun z _ => hn (List.ofFn z)))
    simpa only [C, productJetNormSq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.sum_mul] using h

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
