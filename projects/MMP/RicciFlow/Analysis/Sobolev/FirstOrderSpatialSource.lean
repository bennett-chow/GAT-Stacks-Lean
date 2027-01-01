/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

/-! # Spatial derivatives of a finite first-order source: native contract -/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

/-- The actual finite first-order source has the displayed bounded spatial weak derivatives. -/
def finiteFirstOrderSpatialSourceContract {n : ℕ} {ι : Type*} [Fintype ι]
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n)))
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (a : ι → ι → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (b : ι → ι → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (U : ι → Lp ℝ 2 μ) (D : ι → Fin n → Lp ℝ 2 μ)
      (Hess : ι → Fin n → Fin n → Lp ℝ 2 μ) (F : ι → Lp ℝ 2 μ),
      (∀ j l, HasProductWeakDerivative μ Ω (D j l) (U j) (some l)) →
      (∀ j k l, HasProductWeakDerivative μ Ω (Hess j k l) (D j k) (some l)) →
      (∀ i, F i =ᵐ[μ] fun p =>
        (∑ j, a i j p * U j p) + ∑ j, ∑ k, b i j k p * D j k p) →
      ∃ G : ι → Fin n → Lp ℝ 2 μ,
        (∑ i, ∑ l, ‖G i l‖ ^ 2) ≤
          C * ((∑ j, ‖U j‖ ^ 2) + (∑ j, ∑ l, ‖D j l‖ ^ 2) +
            ∑ j, ∑ k, ∑ l, ‖Hess j k l‖ ^ 2) ∧
        ∀ i l, HasProductWeakDerivative μ Ω (G i l) (F i) (some l) ∧
          (G i l =ᵐ[μ] fun p =>
            (∑ j, (a i j p * D j l p + coefficientJet (a i j) [some l] p * U j p)) +
              ∑ j, ∑ k, (b i j k p * Hess j k l p +
                coefficientJet (b i j k) [some l] p * D j k p))

open private finite_coefficient_source product_weak_derivative_mul
  product_weak_derivative_sum product_weak_derivative_congr from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

private lemma finite_weighted_spatial_derivative {n : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))) [IsLocallyFiniteMeasure μ]
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (a : ι → κ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) Ω)
    (hb : ∀ i j, MemLp (a i j) ∞ μ)
    (hd : ∀ i j l, MemLp (coefficientJet (a i j) [some l]) ∞ μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : κ → Lp ℝ 2 μ) (D : κ → Fin n → Lp ℝ 2 μ)
      (F : ι → Lp ℝ 2 μ),
      (∀ j l, HasProductWeakDerivative μ Ω (D j l) (U j) (some l)) →
      (∀ i, F i =ᵐ[μ] fun p => ∑ j, a i j p * U j p) →
      ∃ G : ι → Fin n → Lp ℝ 2 μ,
        (∑ i, ∑ l, ‖G i l‖ ^ 2) ≤
          C * ((∑ j, ‖U j‖ ^ 2) + ∑ j, ∑ l, ‖D j l‖ ^ 2) ∧
        ∀ i l, HasProductWeakDerivative μ Ω (G i l) (F i) (some l) ∧
          (G i l =ᵐ[μ] fun p =>
            ∑ j, (a i j p * D j l p + coefficientJet (a i j) [some l] p * U j p)) := by
  classical
  let A := fun i l (p : κ × Fin 2) =>
    ![a i p.1, coefficientJet (a i p.1) [some l]] p.2
  have hA (i l) (p : κ × Fin 2) : MemLp (A i l p) ∞ μ := by
    rcases p with ⟨j, k⟩
    fin_cases k
    · exact hb i j
    · exact hd i j l
  choose Cs hCs hsource using fun i l => finite_coefficient_source (A i l) (hA i l)
  refine ⟨∑ i, ∑ l, Cs i l,
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg fun l _ => hCs i l), ?_⟩
  intro U D F hD hF
  let Y := fun l (p : κ × Fin 2) => ![D p.1 l, U p.1] p.2
  choose G hGe hGn using fun i l => hsource i l (Y l)
  let B := (∑ j, ‖U j‖ ^ 2) + ∑ j, ∑ l, ‖D j l‖ ^ 2
  have hYn (l) : (∑ p, ‖Y l p‖ ^ 2) ≤ B := by
    have hn : (∑ j, ‖D j l‖ ^ 2) ≤ ∑ j, ∑ k, ‖D j k‖ ^ 2 :=
      Finset.sum_le_sum fun j _ => Finset.single_le_sum
        (fun k _ => sq_nonneg ‖D j k‖) (Finset.mem_univ l)
    calc
      _ = ∑ j, (‖D j l‖ ^ 2 + ‖U j‖ ^ 2) := by
        simp [Y, Fintype.sum_prod_type, Fin.sum_univ_two]
      _ = (∑ j, ‖U j‖ ^ 2) + ∑ j, ‖D j l‖ ^ 2 := by
        rw [Finset.sum_add_distrib]; ring
      _ ≤ B := add_le_add le_rfl hn
  refine ⟨G, ?_, ?_⟩
  · calc
      _ ≤ ∑ i, ∑ l, Cs i l * B := Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun l _ => (hGn i l).trans
          (mul_le_mul_of_nonneg_left (hYn l) (hCs i l))
      _ = _ := by simp only [← Finset.sum_mul, B]
  · intro i l
    have hGeq : G i l =ᵐ[μ] fun p =>
        ∑ j, (a i j p * D j l p + coefficientJet (a i j) [some l] p * U j p) := by
      filter_upwards [hGe i l] with p hp
      convert hp using 1
      simp [A, Y, Fintype.sum_prod_type, Fin.sum_univ_two]
    have hweak (j) := product_weak_derivative_mul hΩ
      ((Lp.memLp (U j)).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
      ((Lp.memLp (D j l)).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
      (ha i j) (hD j l)
    have hs := product_weak_derivative_sum Finset.univ
      (fun j p => a i j p * U j p)
      (fun j p => a i j p * D j l p + coefficientJet (a i j) [some l] p * U j p)
      (some l) (fun j _ => hweak j)
    exact ⟨product_weak_derivative_congr hs (EventuallyEq.symm (hF i))
      (EventuallyEq.symm hGeq), hGeq⟩

/-- Differentiate the actual first-order source using its existing spatial jets and Hessians. -/
theorem finite_first_order_spatial_source {n : ℕ} {ι : Type*} [Fintype ι]
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))) [IsLocallyFiniteMeasure μ]
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (a : ι → ι → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (b : ι → ι → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) Ω)
    (hb : ∀ i j k, ContDiffOn ℝ ∞ (b i j k) Ω)
    (ha₀ : ∀ i j, MemLp (a i j) ∞ μ)
    (ha₁ : ∀ i j l, MemLp (coefficientJet (a i j) [some l]) ∞ μ)
    (hb₀ : ∀ i j k, MemLp (b i j k) ∞ μ)
    (hb₁ : ∀ i j k l, MemLp (coefficientJet (b i j k) [some l]) ∞ μ) :
    finiteFirstOrderSpatialSourceContract μ Ω a b := by
  classical
  let A := fun i => Sum.elim (a i) (fun jk : ι × Fin n => b i jk.1 jk.2)
  have hA (i) (j : ι ⊕ (ι × Fin n)) : ContDiffOn ℝ ∞ (A i j) Ω := by
    rcases j with j | ⟨j, k⟩
    · exact ha i j
    · exact hb i j k
  have hA₀ (i) (j : ι ⊕ (ι × Fin n)) : MemLp (A i j) ∞ μ := by
    rcases j with j | ⟨j, k⟩
    · exact ha₀ i j
    · exact hb₀ i j k
  have hA₁ (i) (j : ι ⊕ (ι × Fin n)) (l) :
      MemLp (coefficientJet (A i j) [some l]) ∞ μ := by
    rcases j with j | ⟨j, k⟩
    · exact ha₁ i j l
    · exact hb₁ i j k l
  obtain ⟨C, hC, hsource⟩ := finite_weighted_spatial_derivative μ Ω hΩ A hA hA₀ hA₁
  refine ⟨2 * C, mul_nonneg (by norm_num) hC, ?_⟩
  intro U D Hess F hD hH hF
  let U' := Sum.elim U (fun jk : ι × Fin n => D jk.1 jk.2)
  let D' := fun j l => Sum.elim (fun j => D j l)
    (fun jk : ι × Fin n => Hess jk.1 jk.2 l) j
  have hD' (j : ι ⊕ (ι × Fin n)) (l) :
      HasProductWeakDerivative μ Ω (D' j l) (U' j) (some l) := by
    rcases j with j | ⟨j, k⟩
    · exact hD j l
    · exact hH j k l
  have hF' (i) : F i =ᵐ[μ] fun p => ∑ j, A i j p * U' j p := by
    simpa only [A, U', Fintype.sum_sum_type, Fintype.sum_prod_type,
      Sum.elim_inl, Sum.elim_inr] using hF i
  obtain ⟨G, hnorm, hG⟩ := hsource U' D' F hD' hF'
  have hinput : (∑ j, ‖U' j‖ ^ 2) + (∑ j, ∑ l, ‖D' j l‖ ^ 2) ≤
      2 * ((∑ j, ‖U j‖ ^ 2) + (∑ j, ∑ l, ‖D j l‖ ^ 2) +
        ∑ j, ∑ k, ∑ l, ‖Hess j k l‖ ^ 2) := by
    simp only [U', D', Fintype.sum_sum_type, Fintype.sum_prod_type,
      Sum.elim_inl, Sum.elim_inr]
    have hu : 0 ≤ ∑ j, ‖U j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hh : 0 ≤ ∑ j, ∑ k, ∑ l, ‖Hess j k l‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [hu, hh]
  refine ⟨G, ?_, ?_⟩
  · exact (hnorm.trans (mul_le_mul_of_nonneg_left hinput hC)).trans_eq (by ring)
  · intro i l
    simpa only [A, U', D', Fintype.sum_sum_type, Fintype.sum_prod_type,
      Sum.elim_inl, Sum.elim_inr] using hG i l

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
