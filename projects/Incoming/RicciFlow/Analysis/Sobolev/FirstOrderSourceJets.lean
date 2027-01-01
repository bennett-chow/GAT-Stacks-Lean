/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.FirstOrderSpatialSource

/-! # Finite-order jets of the actual first-order source and its spatial derivatives -/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

/-- Finite-order source and spatial-source jets, tied to the prescribed fields and forcing. -/
def firstOrderSourceJetContract {n : ℕ} {ι : Type*} [Fintype ι] (m : ℕ)
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n)))
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (a : ι → ι → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (b : ι → ι → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (U F : ι → Lp ℝ 2 μ) (D : ι → Fin n → Lp ℝ 2 μ)
      (Hess : ι → Fin n → Fin n → Lp ℝ 2 μ)
      (UJ : ι → List (JetDirection n) → Lp ℝ 2 μ)
      (DJ : ι → Fin n → List (JetDirection n) → Lp ℝ 2 μ)
      (HJ : ι → Fin n → Fin n → List (JetDirection n) → Lp ℝ 2 μ),
      (∀ i, HasProductWeakJet m μ Ω (U i) (UJ i)) →
      (∀ i l, HasProductWeakJet m μ Ω (D i l) (DJ i l)) →
      (∀ i l j, HasProductWeakJet m μ Ω (Hess i l j) (HJ i l j)) →
      (∀ i l, HasProductWeakDerivative μ Ω (D i l) (U i) (some l)) →
      (∀ i l j, HasProductWeakDerivative μ Ω (Hess i l j) (D i l) (some j)) →
      (∀ i, F i =ᵐ[μ] fun p =>
        (∑ j, a i j p * U j p) + ∑ j, ∑ l, b i j l p * D j l p) →
      ∃ K : ι → List (JetDirection n) → Lp ℝ 2 μ,
      ∃ GJ : ι → Fin n → List (JetDirection n) → Lp ℝ 2 μ,
        (∑ i, productJetNormSq m (K i)) +
          (∑ i, ∑ l, productJetNormSq m (GJ i l)) ≤
          C * ((∑ i, productJetNormSq m (UJ i)) +
            (∑ i, ∑ l, productJetNormSq m (DJ i l)) +
              ∑ i, ∑ l, ∑ j, productJetNormSq m (HJ i l j)) ∧
        (∀ i, HasProductWeakJet m μ Ω (F i) (K i)) ∧
        ∀ i l, HasProductWeakDerivative μ Ω (GJ i l []) (F i) (some l) ∧
          HasProductWeakJet m μ Ω (GJ i l []) (GJ i l) ∧
          (GJ i l [] =ᵐ[μ] fun p =>
            (∑ j, (a i j p * D j l p + coefficientJet (a i j) [some l] p * U j p)) +
              ∑ j, ∑ k, (b i j k p * Hess j k l p +
                coefficientJet (b i j k) [some l] p * D j k p))

open private productJetMul productJetMul_bound product_weak_jet_mul
  product_weak_jet_sum productJetNormSq_sum_bound productJetNormSq_nonneg
  product_weak_jet_of_self product_weak_derivative_congr coefficient_jet_smooth from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

private lemma coefficientJet_append {n : ℕ}
    (a : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (u v : List (JetDirection n)) :
    coefficientJet (coefficientJet a v) u = coefficientJet a (u ++ v) := by
  induction u with
  | nil => rfl
  | cons d u ih => simp only [List.cons_append, coefficientJet, ih]

private lemma finite_weighted_jet {n : ℕ} {κ : Type*} [Fintype κ] (m : ℕ)
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))) [IsLocallyFiniteMeasure μ]
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (a : κ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (ha : ∀ j, ContDiffOn ℝ ∞ (a j) Ω)
    (hb : ∀ j z, MemLp (coefficientJet (a j) z) ∞ μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : κ → Lp ℝ 2 μ)
      (J : κ → List (JetDirection n) → Lp ℝ 2 μ) (F : Lp ℝ 2 μ),
      (∀ j, HasProductWeakJet m μ Ω (U j) (J j)) →
      (F =ᵐ[μ] fun p => ∑ j, a j p * U j p) →
      ∃ K : List (JetDirection n) → Lp ℝ 2 μ,
        HasProductWeakJet m μ Ω F K ∧
        productJetNormSq m K ≤ C * ∑ j, productJetNormSq m (J j) := by
  classical
  choose C hC hbound using fun j => productJetMul_bound (a j) (hb j) m
  refine ⟨(Fintype.card κ : ℝ) * ∑ j, C j,
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ => hC j), ?_⟩
  intro U J F hJ hF
  let L := fun j => productJetMul (a j) (hb j) (J j)
  let K := fun z => ∑ j, L j z
  have hj := product_weak_jet_sum Finset.univ (fun j p => a j p * U j p) L
    (fun j _ => product_weak_jet_mul hΩ (a j) (ha j) (hb j) (U j) (J j) (hJ j))
  refine ⟨K, ⟨hj.1.trans hF.symm, hj.2⟩, ?_⟩
  have hn := productJetNormSq_sum_bound Finset.univ L m
  have hinput (j) : productJetNormSq m (J j) ≤ ∑ j, productJetNormSq m (J j) :=
    Finset.single_le_sum (fun j _ => productJetNormSq_nonneg m (J j)) (Finset.mem_univ j)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    (hbound j (J j)).trans (mul_le_mul_of_nonneg_left (hinput j) (hC j)))
  have hh := hn.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))
  simpa only [Finset.card_univ, ← Finset.sum_mul, mul_assoc] using hh

/-- Construct source and spatial-source jets without assuming higher source regularity. -/
theorem first_order_source_jets {n : ℕ} {ι : Type*} [Fintype ι] (m : ℕ)
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))) [IsLocallyFiniteMeasure μ]
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (a : ι → ι → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (b : ι → ι → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) Ω)
    (hb : ∀ i j l, ContDiffOn ℝ ∞ (b i j l) Ω)
    (haB : ∀ i j z, MemLp (coefficientJet (a i j) z) ∞ μ)
    (hbB : ∀ i j l z, MemLp (coefficientJet (b i j l) z) ∞ μ) :
    firstOrderSourceJetContract m μ Ω a b := by
  classical
  let A := fun i => Sum.elim (a i) (fun jl : ι × Fin n => b i jl.1 jl.2)
  have hA (i) (j : ι ⊕ (ι × Fin n)) : ContDiffOn ℝ ∞ (A i j) Ω := by
    rcases j with j | ⟨j, l⟩
    · exact ha i j
    · exact hb i j l
  have hAB (i) (j : ι ⊕ (ι × Fin n)) (z) : MemLp (coefficientJet (A i j) z) ∞ μ := by
    rcases j with j | ⟨j, l⟩
    · exact haB i j z
    · exact hbB i j l z
  let B := fun i l (j : (ι ⊕ (ι × Fin n)) × Fin 2) =>
    ![A i j.1, coefficientJet (A i j.1) [some l]] j.2
  have hB (i l) (j : (ι ⊕ (ι × Fin n)) × Fin 2) : ContDiffOn ℝ ∞ (B i l j) Ω := by
    rcases j with ⟨j, k⟩
    fin_cases k
    · exact hA i j
    · exact coefficient_jet_smooth hΩ (hA i j) [some l]
  have hBB (i l) (j : (ι ⊕ (ι × Fin n)) × Fin 2) (z) :
      MemLp (coefficientJet (B i l j) z) ∞ μ := by
    rcases j with ⟨j, k⟩
    fin_cases k
    · exact hAB i j z
    · change MemLp (coefficientJet (coefficientJet (A i j) [some l]) z) ∞ μ
      rw [coefficientJet_append]
      exact hAB i j (z ++ [some l])
  choose C hC hsource using fun i => finite_weighted_jet m μ Ω hΩ (A i) (hA i) (hAB i)
  choose Cg hCg hgradient using fun i l =>
    finite_weighted_jet m μ Ω hΩ (B i l) (hB i l) (hBB i l)
  obtain ⟨_Cd, _hCd, hdiff⟩ := finite_first_order_spatial_source μ Ω hΩ a b ha hb
    (fun i j => haB i j []) (fun i j l => haB i j [some l])
    (fun i j l => hbB i j l []) (fun i j k l => hbB i j k [some l])
  refine ⟨(∑ i, C i) + 2 * ∑ i, ∑ l, Cg i l,
    add_nonneg (Finset.sum_nonneg fun i _ => hC i)
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun l _ => hCg i l)), ?_⟩
  intro U F D Hess UJ DJ HJ hUJ hDJ hHJ hD hH hF
  let Y := Sum.elim U (fun jl : ι × Fin n => D jl.1 jl.2)
  let YJ := Sum.elim UJ (fun jl : ι × Fin n => DJ jl.1 jl.2)
  let DY := fun l => Sum.elim (fun j => D j l) (fun jk : ι × Fin n => Hess jk.1 jk.2 l)
  let DYJ := fun l => Sum.elim (fun j => DJ j l) (fun jk : ι × Fin n => HJ jk.1 jk.2 l)
  have hY (j : ι ⊕ (ι × Fin n)) : HasProductWeakJet m μ Ω (Y j) (YJ j) := by
    rcases j with j | ⟨j, l⟩
    · exact hUJ j
    · exact hDJ j l
  have hDY (l) (j : ι ⊕ (ι × Fin n)) : HasProductWeakJet m μ Ω (DY l j) (DYJ l j) := by
    rcases j with j | ⟨j, k⟩
    · exact hDJ j l
    · exact hHJ j k l
  have hFe (i) : F i =ᵐ[μ] fun p => ∑ j, A i j p * Y j p := by
    simpa only [A, Y, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Sum.elim_inl, Sum.elim_inr] using hF i
  choose K hK hKn using fun i => hsource i Y YJ (F i) hY (hFe i)
  choose G _hGn hG using hdiff U D Hess F hD hH hF
  let Z := fun l (j : (ι ⊕ (ι × Fin n)) × Fin 2) => ![DY l j.1, Y j.1] j.2
  let ZJ := fun l (j : (ι ⊕ (ι × Fin n)) × Fin 2) => ![DYJ l j.1, YJ j.1] j.2
  have hZ (l) (j : (ι ⊕ (ι × Fin n)) × Fin 2) :
      HasProductWeakJet m μ Ω (Z l j) (ZJ l j) := by
    rcases j with ⟨j, k⟩
    fin_cases k
    · exact hDY l j
    · exact hY j
  have hGe (i l) : G i l =ᵐ[μ] fun p => ∑ j, B i l j p * Z l j p := by
    convert (hG i l).2 using 1
    ext p
    simp only [B, Z, A, DY, Y, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  choose GJ hGJ hGJn using fun i l => hgradient i l (Z l) (ZJ l) (G i l) (hZ l) (hGe i l)
  refine ⟨K, GJ, ?_, hK, fun i l => ⟨?_, product_weak_jet_of_self (hGJ i l),
    (hGJ i l).1.trans (hG i l).2⟩⟩
  · let N := (∑ i, productJetNormSq m (UJ i)) +
      (∑ i, ∑ l, productJetNormSq m (DJ i l)) +
        ∑ i, ∑ l, ∑ j, productJetNormSq m (HJ i l j)
    have hDYsum (l) : (∑ j, productJetNormSq m (DYJ l j)) ≤
        (∑ i, ∑ k, productJetNormSq m (DJ i k)) +
          ∑ i, ∑ k, ∑ j, productJetNormSq m (HJ i k j) := by
      simp only [DYJ, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Sum.elim_inl, Sum.elim_inr]
      exact add_le_add (Finset.sum_le_sum fun i _ => Finset.single_le_sum
        (fun k _ => productJetNormSq_nonneg m (DJ i k)) (Finset.mem_univ l))
        (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => Finset.single_le_sum
          (fun j _ => productJetNormSq_nonneg m (HJ i k j)) (Finset.mem_univ l))
    have hYsum : (∑ j, productJetNormSq m (YJ j)) ≤ N := by
      simp only [YJ, N, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Sum.elim_inl, Sum.elim_inr]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ =>
          productJetNormSq_nonneg m (HJ i k j))
    have hZsum (l) : (∑ j, productJetNormSq m (ZJ l j)) ≤ 2 * N := by
      have hu : 0 ≤ ∑ i, productJetNormSq m (UJ i) :=
        Finset.sum_nonneg fun i _ => productJetNormSq_nonneg m (UJ i)
      have hh : 0 ≤ ∑ i, ∑ k, ∑ j, productJetNormSq m (HJ i k j) :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
          Finset.sum_nonneg fun j _ => productJetNormSq_nonneg m (HJ i k j)
      have hz : (∑ j, productJetNormSq m (ZJ l j)) =
          (∑ j, productJetNormSq m (DYJ l j)) + ∑ j, productJetNormSq m (YJ j) := by
        simp [ZJ, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib]
      rw [hz]
      have hd := hDYsum l
      dsimp only [N] at hYsum ⊢
      linarith only [hd, hYsum, hu, hh]
    have hk := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      (hKn i).trans (mul_le_mul_of_nonneg_left hYsum (hC i)))
    have hg := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun l _ =>
        (hGJn i l).trans (mul_le_mul_of_nonneg_left (hZsum l) (hCg i l))))
    simp only [← Finset.sum_mul] at hk hg
    exact (add_le_add hk hg).trans_eq (by dsimp only [N]; ring)
  · exact product_weak_derivative_congr (hG i l).1 EventuallyEq.rfl (hGJ i l).1.symm

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
