/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! Quantitative uncovered mass from actual finite greedy layers and collars. -/
noncomputable section
open Set MeasureTheory Function
open scoped BigOperators
namespace MeasureTheory

/-- Disjoint inner layers, residual covering bounds, and controlled outer
collars give the quantitative loss C/N+omega. The residual recursion is exact. -/
theorem measureReal_uncovered_le_of_greedy_layers
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (A : Set X) (T E O : ℕ → Set X) (hT : T 0 = A)
    (hrec : ∀ n, T (n + 1) = T n \ O n)
    (hE : ∀ n, MeasurableSet (E n)) (hdis : Pairwise (Disjoint on E))
    {C ω : ℝ} (hC : 0 ≤ C) (hω : 0 ≤ ω)
    (hcover : ∀ n, μ.real (T n) ≤ C * μ.real (E n))
    (hcollar : ∀ n, μ.real (O n \ E n) ≤ ω * μ.real (E n))
    {N : ℕ} (hN : 0 < N) :
    μ.real (A \ ⋃ n ∈ Finset.range N, E n) ≤
      (C / (N : ℝ) + ω) * μ.real univ := by
  classical
  have hanti : Antitone T := antitone_nat_of_succ_le fun n => by
    rw [hrec]
    exact sdiff_subset
  have hres (n : ℕ) : T n = A \ ⋃ k ∈ Finset.range n, O k := by
    induction n with
    | zero => simp [hT]
    | succ n ih =>
      rw [hrec, ih, Finset.range_add_one]
      have hu : (⋃ k ∈ insert n (Finset.range n), O k) =
          O n ∪ ⋃ k ∈ Finset.range n, O k := by
        ext x
        simp
      rw [hu]
      ext x
      simp only [mem_sdiff, mem_union]
      tauto
  have hsum : (∑ n ∈ Finset.range N, μ.real (E n)) ≤ μ.real univ := by
    rw [← measureReal_biUnion_finset (fun i _ j _ hij => hdis hij) (fun i _ => hE i)]
    exact measureReal_mono (subset_univ _) (measure_ne_top _ _)
  have hresbound : μ.real (T N) ≤ C / (N : ℝ) * μ.real univ := by
    have hsumT := Finset.sum_le_sum (s := Finset.range N) (fun n hn =>
      (measureReal_mono (hanti (Finset.mem_range.mp hn).le) (measure_ne_top _ _)).trans
        (hcover n))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at hsumT
    have htot := mul_le_mul_of_nonneg_left hsum hC
    have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
    have hp : μ.real (T N) * (N : ℝ) ≤ C * μ.real univ := by
      nlinarith [hsumT.trans htot]
    have hd := (le_div_iff₀ hNreal).mpr hp
    simpa only [div_mul_eq_mul_div] using hd
  have hsub : (A \ ⋃ n ∈ Finset.range N, E n) ⊆
      T N ∪ ⋃ n ∈ Finset.range N, O n \ E n := by
    intro x hx
    by_cases ht : x ∈ T N
    · exact Or.inl ht
    · right
      rw [hres] at ht
      have hout : x ∈ ⋃ n ∈ Finset.range N, O n := by
        by_contra hnot
        exact ht ⟨hx.1, hnot⟩
      obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.mp hout
      exact mem_iUnion₂.mpr ⟨n, hn, hxn, fun hxe => hx.2 (mem_iUnion₂.mpr ⟨n, hn, hxe⟩)⟩
  have hcollars : μ.real (⋃ n ∈ Finset.range N, O n \ E n) ≤ ω * μ.real univ := by
    apply (measureReal_biUnion_finset_le (Finset.range N) (fun n => O n \ E n)).trans
    apply (Finset.sum_le_sum (fun n _ => hcollar n)).trans
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsum hω
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add hresbound hcollars).trans_eq (by ring)))
end MeasureTheory
