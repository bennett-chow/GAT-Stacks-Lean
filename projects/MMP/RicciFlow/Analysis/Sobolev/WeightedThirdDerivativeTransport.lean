/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.FirstOrderSpatialSource

/-! # Transport of third spatial and mixed derivatives: native contract -/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

/-- Multiplication by a smooth weight preserves the supplied canonical lower derivatives. -/
def weightedThirdDerivativeTransportContract {n : ℕ}
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n)))
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ N : ℝ, 0 ≤ N ∧ ∀ (U Dt : Lp ℝ 2 μ) (DU : Fin n → Lp ℝ 2 μ)
    (Hess : Fin n → Fin n → Lp ℝ 2 μ)
    (Third : Fin n → Fin n → Fin n → Lp ℝ 2 μ) (Mixed : Fin n → Lp ℝ 2 μ)
    (J : List (JetDirection n) → Lp ℝ 2 μ) (K : Fin n → Fin n → Lp ℝ 2 μ),
    (∀ i, HasProductWeakDerivative μ Ω (DU i) U (some i)) →
    HasProductWeakDerivative μ Ω Dt U none →
    (∀ i j, HasProductWeakDerivative μ Ω (Hess i j) (DU i) (some j)) →
    (∀ i j k, HasProductWeakDerivative μ Ω (Third i j k) (Hess i j) (some k)) →
    (∀ i, HasProductWeakDerivative μ Ω (Mixed i) (DU i) none) →
    HasProductWeakJet 1 μ Ω (fun p => w p * U p) J →
    (∀ i j, HasProductWeakDerivative μ Ω (K i j) (J [some i]) (some j)) →
    ∃ Q : Fin n → Fin n → Fin n → Lp ℝ 2 μ,
    ∃ R : Fin n → Lp ℝ 2 μ,
      ((∑ i, ∑ j, ∑ k, ‖Q i j k‖ ^ 2) + ∑ i, ‖R i‖ ^ 2) ≤
        N * (‖U‖ ^ 2 + ‖Dt‖ ^ 2 + (∑ i, ‖DU i‖ ^ 2) +
          (∑ i, ∑ j, ‖Hess i j‖ ^ 2) +
          (∑ i, ∑ j, ∑ k, ‖Third i j k‖ ^ 2) + ∑ i, ‖Mixed i‖ ^ 2) ∧
      (∀ i j k, HasProductWeakDerivative μ Ω (Q i j k) (K i j) (some k)) ∧
      (∀ i, HasProductWeakDerivative μ Ω (R i) (J [some i]) none) ∧
      ∀ i, HasProductWeakDerivative μ Ω (R i) (J [none]) (some i)

open private finite_coefficient_source product_weak_derivative_mul
  product_weak_derivative_sum product_weak_derivative_congr product_weak_derivative_unique
  product_weak_derivative_comm coefficient_jet_smooth from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

private lemma finite_weighted_direction {n : ℕ} {κ : Type*} [Fintype κ]
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))) [IsLocallyFiniteMeasure μ]
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (a : κ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (d : JetDirection n)
    (ha : ∀ j, ContDiffOn ℝ ∞ (a j) Ω)
    (hb : ∀ j, MemLp (a j) ∞ μ)
    (hd : ∀ j, MemLp (coefficientJet (a j) [d]) ∞ μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U D : κ → Lp ℝ 2 μ) (F : Lp ℝ 2 μ),
      (∀ j, HasProductWeakDerivative μ Ω (D j) (U j) d) →
      (F =ᵐ[μ] fun p => ∑ j, a j p * U j p) →
      ∃ G : Lp ℝ 2 μ,
        ‖G‖ ^ 2 ≤ C * ((∑ j, ‖U j‖ ^ 2) + ∑ j, ‖D j‖ ^ 2) ∧
        HasProductWeakDerivative μ Ω G F d ∧
        G =ᵐ[μ] fun p =>
          ∑ j, (a j p * D j p + coefficientJet (a j) [d] p * U j p) := by
  classical
  let A := fun p : κ × Fin 2 => ![a p.1, coefficientJet (a p.1) [d]] p.2
  have hA (p : κ × Fin 2) : MemLp (A p) ∞ μ := by
    rcases p with ⟨j, k⟩
    fin_cases k
    · exact hb j
    · exact hd j
  obtain ⟨C, hC, hs⟩ := finite_coefficient_source A hA
  refine ⟨C, hC, ?_⟩
  intro U D F hD hF
  let Y := fun p : κ × Fin 2 => ![D p.1, U p.1] p.2
  obtain ⟨G, hGe, hGn⟩ := hs Y
  have he : G =ᵐ[μ] fun p =>
      ∑ j, (a j p * D j p + coefficientJet (a j) [d] p * U j p) := by
    simpa only [A, Y, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using hGe
  have hn : (∑ p, ‖Y p‖ ^ 2) = (∑ j, ‖U j‖ ^ 2) + ∑ j, ‖D j‖ ^ 2 := by
    simp only [Y, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_add_distrib]
    ring
  refine ⟨G, by simpa only [hn] using hGn, ?_, he⟩
  have hw (j) := product_weak_derivative_mul hΩ
    ((Lp.memLp (U j)).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    ((Lp.memLp (D j)).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    (ha j) (hD j)
  exact product_weak_derivative_congr
    (product_weak_derivative_sum Finset.univ _ _ d (fun j _ => hw j)) hF.symm he.symm

private lemma weighted_lower_formulas {n : ℕ}
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))) [IsLocallyFiniteMeasure μ]
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (hμΩ : ∀ᵐ p ∂μ, p ∈ Ω) (w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (hw : ContDiffOn ℝ ∞ w Ω)
    (hb : ∀ z, z.length ≤ 3 → MemLp (coefficientJet w z) ∞ μ)
    (U : Lp ℝ 2 μ) (DU : Fin n → Lp ℝ 2 μ)
    (Hess : Fin n → Fin n → Lp ℝ 2 μ)
    (J : List (JetDirection n) → Lp ℝ 2 μ) (K : Fin n → Fin n → Lp ℝ 2 μ)
    (hD : ∀ i, HasProductWeakDerivative μ Ω (DU i) U (some i))
    (hH : ∀ i j, HasProductWeakDerivative μ Ω (Hess i j) (DU i) (some j))
    (hJ : HasProductWeakJet 1 μ Ω (fun p => w p * U p) J)
    (hK : ∀ i j, HasProductWeakDerivative μ Ω (K i j) (J [some i]) (some j)) :
    (∀ i, J [some i] =ᵐ[μ] fun p =>
      w p * DU i p + coefficientJet w [some i] p * U p) ∧
    ∀ i j, K i j =ᵐ[μ] fun p =>
      (w p * Hess i j p + coefficientJet w [some j] p * DU i p) +
        (coefficientJet w [some i] p * DU j p +
          coefficientJet w [some j, some i] p * U p) := by
  have hfirst (i) : J [some i] =ᵐ[μ] fun p =>
      w p * DU i p + coefficientJet w [some i] p * U p := by
    obtain ⟨C, hC, hs⟩ := finite_weighted_direction μ Ω hΩ
      (fun _ : Unit => w) (some i) (fun _ => hw)
      (fun _ => hb [] (by simp)) (fun _ => hb [some i] (by simp))
    obtain ⟨G, hGn, hG, he⟩ := hs (fun _ => U) (fun _ => DU i) (J [])
      (fun _ => hD i) (by simpa using hJ.1)
    have hEq := product_weak_derivative_unique hΩ hμΩ (hJ.2 [] (by simp) (some i)) hG
    simpa only [hEq, Fintype.sum_unique] using he
  refine ⟨hfirst, ?_⟩
  intro i j
  let a : Fin 2 → ℝ × EuclideanSpace ℝ (Fin n) → ℝ := ![w, coefficientJet w [some i]]
  have ha (k) : ContDiffOn ℝ ∞ (a k) Ω := by
    fin_cases k
    · exact hw
    · exact coefficient_jet_smooth hΩ hw [some i]
  have ha₀ (k) : MemLp (a k) ∞ μ := by
    fin_cases k
    · exact hb [] (by simp)
    · exact hb [some i] (by simp)
  have ha₁ (k) : MemLp (coefficientJet (a k) [some j]) ∞ μ := by
    fin_cases k
    · exact hb [some j] (by simp)
    · exact hb [some j, some i] (by simp)
  obtain ⟨C, hC, hs⟩ := finite_weighted_direction μ Ω hΩ a (some j) ha ha₀ ha₁
  have hd (k : Fin 2) : HasProductWeakDerivative μ Ω
      (![Hess i j, DU j] k) (![DU i, U] k) (some j) := by
    fin_cases k
    · exact hH i j
    · exact hD j
  obtain ⟨G, hGn, hG, he⟩ := hs ![DU i, U] ![Hess i j, DU j] (J [some i]) hd
    (by simpa [a, Fin.sum_univ_two] using hfirst i)
  have hEq := product_weak_derivative_unique hΩ hμΩ (hK i j) hG
  rw [hEq]
  simpa [a, Fin.sum_univ_two, coefficientJet] using he

private lemma input_norm_bounds {n : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (U Dt : Lp ℝ 2 μ) (DU : Fin n → Lp ℝ 2 μ)
    (Hess : Fin n → Fin n → Lp ℝ 2 μ)
    (Third : Fin n → Fin n → Fin n → Lp ℝ 2 μ) (Mixed : Fin n → Lp ℝ 2 μ) :
    let B := ‖U‖ ^ 2 + ‖Dt‖ ^ 2 + (∑ i, ‖DU i‖ ^ 2) +
      (∑ i, ∑ j, ‖Hess i j‖ ^ 2) +
      (∑ i, ∑ j, ∑ k, ‖Third i j k‖ ^ 2) + ∑ i, ‖Mixed i‖ ^ 2
    ‖U‖ ^ 2 ≤ B ∧ ‖Dt‖ ^ 2 ≤ B ∧ (∀ i, ‖DU i‖ ^ 2 ≤ B) ∧
      (∀ i j, ‖Hess i j‖ ^ 2 ≤ B) ∧ (∀ i j k, ‖Third i j k‖ ^ 2 ≤ B) ∧
      ∀ i, ‖Mixed i‖ ^ 2 ≤ B := by
  classical
  let sd := ∑ i, ‖DU i‖ ^ 2
  let sh := ∑ i, ∑ j, ‖Hess i j‖ ^ 2
  let st := ∑ i, ∑ j, ∑ k, ‖Third i j k‖ ^ 2
  let sm := ∑ i, ‖Mixed i‖ ^ 2
  have hd : 0 ≤ sd := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hh : 0 ≤ sh := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ht : 0 ≤ st := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hm : 0 ≤ sm := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hu := sq_nonneg ‖U‖
  have hdt := sq_nonneg ‖Dt‖
  change ‖U‖ ^ 2 ≤ _ ∧ ‖Dt‖ ^ 2 ≤ _ ∧ _
  refine ⟨by linarith only [hd, hh, ht, hm, hdt],
    by linarith only [hd, hh, ht, hm, hu], ?_, ?_, ?_, ?_⟩
  · intro i
    have hi : ‖DU i‖ ^ 2 ≤ sd :=
      Finset.single_le_sum (fun j _ => sq_nonneg ‖DU j‖) (Finset.mem_univ i)
    linarith only [hi, hh, ht, hm, hu, hdt]
  · intro i j
    have hij : ‖Hess i j‖ ^ 2 ≤ sh :=
      (Finset.single_le_sum (fun k _ => sq_nonneg ‖Hess i k‖) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ =>
          sq_nonneg ‖Hess k l‖) (Finset.mem_univ i))
    linarith only [hij, hd, ht, hm, hu, hdt]
  · intro i j k
    have hijk : ‖Third i j k‖ ^ 2 ≤ st :=
      (Finset.single_le_sum (fun l _ => sq_nonneg ‖Third i j l‖) (Finset.mem_univ k)).trans
        ((Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun m _ =>
          sq_nonneg ‖Third i l m‖) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun m _ =>
            Finset.sum_nonneg fun o _ => sq_nonneg ‖Third l m o‖) (Finset.mem_univ i)))
    linarith only [hijk, hd, hh, hm, hu, hdt]
  · intro i
    have hi : ‖Mixed i‖ ^ 2 ≤ sm :=
      Finset.single_le_sum (fun j _ => sq_nonneg ‖Mixed j‖) (Finset.mem_univ i)
    linarith only [hi, hd, hh, ht, hu, hdt]

/-- Transfer higher weak derivatives to the supplied lower derivatives of the weighted field. -/
theorem weighted_third_derivative_transport {n : ℕ}
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))) [IsLocallyFiniteMeasure μ]
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (hμΩ : ∀ᵐ p ∂μ, p ∈ Ω) (w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (hw : ContDiffOn ℝ ∞ w Ω)
    (hb : ∀ z, z.length ≤ 3 → MemLp (coefficientJet w z) ∞ μ) :
    weightedThirdDerivativeTransportContract μ Ω w := by
  classical
  let a := fun i j => ![w, coefficientJet w [some j], coefficientJet w [some i],
    coefficientJet w [some j, some i]]
  have ha (i j) (l : Fin 4) : ContDiffOn ℝ ∞ (a i j l) Ω := by
    fin_cases l
    · exact hw
    · exact coefficient_jet_smooth hΩ hw [some j]
    · exact coefficient_jet_smooth hΩ hw [some i]
    · exact coefficient_jet_smooth hΩ hw [some j, some i]
  have ha₀ (i j) (l : Fin 4) : MemLp (a i j l) ∞ μ := by
    fin_cases l
    · exact hb [] (by simp)
    · exact hb [some j] (by simp)
    · exact hb [some i] (by simp)
    · exact hb [some j, some i] (by simp)
  have ha₁ (i j k) (l : Fin 4) : MemLp (coefficientJet (a i j l) [some k]) ∞ μ := by
    fin_cases l
    · exact hb [some k] (by simp)
    · exact hb [some k, some j] (by simp)
    · exact hb [some k, some i] (by simp)
    · exact hb [some k, some j, some i] (by simp)
  choose Cq hCq hq using fun i j k =>
    finite_weighted_direction μ Ω hΩ (a i j) (some k) (ha i j) (ha₀ i j) (ha₁ i j k)
  let b := fun i => ![w, coefficientJet w [some i]]
  have hbS (i) (l : Fin 2) : ContDiffOn ℝ ∞ (b i l) Ω := by
    fin_cases l
    · exact hw
    · exact coefficient_jet_smooth hΩ hw [some i]
  have hb₀ (i) (l : Fin 2) : MemLp (b i l) ∞ μ := by
    fin_cases l
    · exact hb [] (by simp)
    · exact hb [some i] (by simp)
  have hb₁ (i) (l : Fin 2) : MemLp (coefficientJet (b i l) [none]) ∞ μ := by
    fin_cases l
    · exact hb [none] (by simp)
    · exact hb [none, some i] (by simp)
  choose Cr hCr hr using fun i =>
    finite_weighted_direction μ Ω hΩ (b i) none (hbS i) (hb₀ i) (hb₁ i)
  refine ⟨8 * (∑ i, ∑ j, ∑ k, Cq i j k) + 4 * (∑ i, Cr i), ?_, ?_⟩
  · exact add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => hCq i j k))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => hCr i))
  intro U Dt DU Hess Third Mixed J K hD ht hH hT hM hJ hK
  obtain ⟨hfirst, hsecond⟩ := weighted_lower_formulas μ Ω hΩ hμΩ w hw hb U DU Hess J K
    hD hH hJ hK
  let Y := fun i j => ![Hess i j, DU i, DU j, U]
  let DY := fun i j k => ![Third i j k, Hess i k, Hess j k, DU k]
  have hDY (i j k) (l : Fin 4) :
      HasProductWeakDerivative μ Ω (DY i j k l) (Y i j l) (some k) := by
    fin_cases l
    · exact hT i j k
    · exact hH i k
    · exact hH j k
    · exact hD k
  have hKY (i j) : K i j =ᵐ[μ] fun p => ∑ l, a i j l p * Y i j l p := by
    simpa [a, Y, Fin.sum_univ_succ, add_assoc] using hsecond i j
  choose Q hQn hQw hQe using fun i j k => hq i j k (Y i j) (DY i j k) (K i j)
    (hDY i j k) (hKY i j)
  let X := fun i => ![DU i, U]
  let DX := fun i => ![Mixed i, Dt]
  have hDX (i) (l : Fin 2) : HasProductWeakDerivative μ Ω (DX i l) (X i l) none := by
    fin_cases l
    · exact hM i
    · exact ht
  have hJX (i) : J [some i] =ᵐ[μ] fun p => ∑ l, b i l p * X i l p := by
    simpa [b, X, Fin.sum_univ_two] using hfirst i
  choose R hRn hRw hRe using fun i => hr i (X i) (DX i) (J [some i]) (hDX i) (hJX i)
  refine ⟨Q, R, ?_, hQw, hRw, fun i => product_weak_derivative_comm
    (hJ.2 [] (by simp) (some i)) (hJ.2 [] (by simp) none) (hRw i)⟩
  let B := ‖U‖ ^ 2 + ‖Dt‖ ^ 2 + (∑ i, ‖DU i‖ ^ 2) +
    (∑ i, ∑ j, ‖Hess i j‖ ^ 2) +
    (∑ i, ∑ j, ∑ k, ‖Third i j k‖ ^ 2) + ∑ i, ‖Mixed i‖ ^ 2
  obtain ⟨hUn, hDtn, hDUn, hHn, hTn, hMn⟩ := input_norm_bounds U Dt DU Hess Third Mixed
  have hY (i j l) : ‖Y i j l‖ ^ 2 ≤ B := by
    fin_cases l
    · exact hHn i j
    · exact hDUn i
    · exact hDUn j
    · exact hUn
  have hDY' (i j k l) : ‖DY i j k l‖ ^ 2 ≤ B := by
    fin_cases l
    · exact hTn i j k
    · exact hHn i k
    · exact hHn j k
    · exact hDUn k
  have hQbound (i j k) : ‖Q i j k‖ ^ 2 ≤ Cq i j k * (8 * B) := by
    apply (hQn i j k).trans
    apply mul_le_mul_of_nonneg_left _ (hCq i j k)
    have hy := Finset.sum_le_sum (s := Finset.univ) (fun l _ => hY i j l)
    have hdy := Finset.sum_le_sum (s := Finset.univ) (fun l _ => hDY' i j k l)
    have hh := add_le_add hy hdy
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    norm_num only [Nat.reduceSucc, Nat.cast_ofNat] at hh
    linarith only [hh]
  have hX (i l) : ‖X i l‖ ^ 2 ≤ B := by
    fin_cases l
    · exact hDUn i
    · exact hUn
  have hDX' (i l) : ‖DX i l‖ ^ 2 ≤ B := by
    fin_cases l
    · exact hMn i
    · exact hDtn
  have hRbound (i) : ‖R i‖ ^ 2 ≤ Cr i * (4 * B) := by
    apply (hRn i).trans
    apply mul_le_mul_of_nonneg_left _ (hCr i)
    have hx := Finset.sum_le_sum (s := Finset.univ) (fun l _ => hX i l)
    have hdx := Finset.sum_le_sum (s := Finset.univ) (fun l _ => hDX' i l)
    have hh := add_le_add hx hdx
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    norm_num only [Nat.reduceSucc, Nat.cast_ofNat] at hh
    linarith only [hh]
  calc
    _ ≤ (∑ i, ∑ j, ∑ k, Cq i j k * (8 * B)) + ∑ i, Cr i * (4 * B) :=
      add_le_add (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        Finset.sum_le_sum fun k _ => hQbound i j k)
        (Finset.sum_le_sum fun i _ => hRbound i)
    _ = _ := by simp only [← Finset.sum_mul]; ring

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
