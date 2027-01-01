/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.AnnularRegionLocalization
import HarmonicMaps.QuantitativeStratification.DefiniteScaleSymmetry
import HarmonicMaps.QuantitativeStratification.LocalRefinementStep

/-!
# Actual finite-cutoff test routing at one normalized node

The construction is called once after the whole-ball symmetry tolerance is
chosen. The same T, A, Z and terminal labels are retained. This is a local
routing alternative, not an infinite refinement or a global packing theorem.
-/

section

open Set Metric MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace DeGiorgi

/-- One concrete normalized local construction routes each actual finite-cutoff
failure point to its full carrier/markers or to a larger SAME E/F child.
All constants precede the map and no all-scale-stratum premise is imposed. -/
theorem exists_actual_finite_cutoff_refinement_step
    (d : ℕ) (hd : 0 < d) {Λ ε ν : ℝ}
    (hΛ : 0 ≤ Λ) (hε : 0 < ε) (hν : 0 < ν) :
    ∃ ξ > (0 : ℝ), ∃ Cpack > (0 : ℝ), ∃ Ccontent > (0 : ℝ),
      ∃ σ > (0 : ℝ), σ ≤ 1 / 8 ∧ ∃ L : ℝ, 1 ≤ L ∧
      ∀ {n : ℕ} (o : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)),
      IsDomainStationary hu →
      (∫ z in ball o 20, weakEnergyDensity hu z) ≤ Λ →
      ∀ k : ℕ, k < d →
      let M := sSup ((fun z => regularizedDirichletEnergy hu z 16) '' ball o 1)
      ∃ (T A Z : Set (EuclideanSpace ℝ (Fin d))) (IB IE IF : Type),
        Countable IB ∧ Countable IE ∧ Countable IF ∧
        ∃ (xb : IB → EuclideanSpace ℝ (Fin d)) (rb : IB → ℝ)
          (xe : IE → EuclideanSpace ℝ (Fin d)) (re : IE → ℝ)
          (xf : IF → EuclideanSpace ℝ (Fin d)) (rf : IF → ℝ),
          T ⊆ ball o 2 ∧ Z ⊆ T ∧
          (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
            (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
            (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
              (T \ ⋃ j, range (f j)) = 0) ∧
          A ⊆ ball o 1 ∧ Z ⊆ ball o 1 ∧
          (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
            (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
            (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
              (Z \ ⋃ j, range (f j)) = 0) ∧
          (∀ x ∈ A, T.Nonempty ∧ ∃ s : ℝ, 0 < s ∧
            σ * infDist x T ≤ s ∧ s ≤ 1 / 2 ∧
            IsQuantitativelySymmetric hu (k + 1) ε x s) ∧
          (∀ i, xb i ∈ ball o 2 ∧ 0 < rb i ∧ rb i ≤ 5 ∧
            IsQuantitativelySymmetric hu (k + 1) ε (xb i) (2 * rb i)) ∧
          (∀ i, xe i ∈ ball o 2 ∧ 0 < re i ∧ re i ≤ 1 / 2 ∧
            dist (xe i) o + 17 * re i ≤ 20 ∧
            ball (xe i) (20 * re i) ⊆ ball o 20 ∧
            sSup ((fun z => regularizedDirichletEnergy hu z (16 * re i)) ''
              ball (xe i) (re i)) < M - ξ) ∧
          (∀ i, xf i ∈ ball o 2 ∧ 0 < rf i ∧ rf i ≤ 1 / 32 ∧
            ball (xf i) (20 * rf i) ⊆ ball o 20) ∧
          (∑' i, ENNReal.ofReal (rf i) ^ k) < ENNReal.ofReal ν ∧
          (∑' i, ENNReal.ofReal (rb i) ^ k) ≤ ENNReal.ofReal Ccontent ∧
          (∑' i, ENNReal.ofReal (re i) ^ k) ≤ ENNReal.ofReal Ccontent ∧
          ball o 1 ⊆ A ∪ Z ∪ (⋃ i, ball (xb i) (rb i)) ∪
            (⋃ i, ball (xe i) (re i)) ∪ ⋃ i, ball (xf i) (rf i) ∧
          (∀ {I : Type} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ),
            Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
            (∀ i, ball (x i) (s i) ⊆ ball o 4) →
            (∀ i, (ball (x i) (s i / 2) ∩
              (T ∪ (Z ∪ range xb ∪ range xe ∪ range xf))).Nonempty) →
            ∑' i, ENNReal.ofReal (s i) ^ k ≤ ENNReal.ofReal Cpack) ∧
          ∀ (x : EuclideanSpace ℝ (Fin d)) (t : ℝ), 0 < t →
            x ∈ quantitativeStratumAtScale hu (ball o 1) k ε t →
            (∃ z ∈ T ∪ (Z ∪ range xb ∪ range xe ∪ range xf), dist x z < L * t) ∨
              (∃ i, x ∈ ball (xe i) (re i) ∧ L * t < re i) ∨
              ∃ i, x ∈ ball (xf i) (rf i) ∧ L * t < rf i := by
  classical
  obtain ⟨σB, hσB, δB, hδB, _hσBcap, hterminal⟩ :=
    exists_original_source_terminal_ball_stratum_exclusion d hd Λ ε hε
  let εstep := min δB ε
  have hεstep : 0 < εstep := lt_min hδB hε
  have hstepB : εstep ≤ δB := min_le_left _ _
  have hstepε : εstep ≤ ε := min_le_right _ _
  obtain ⟨ξ, hξ, Cpack, hCpack, Ccontent, hCcontent, σ, hσ, hσcap, hstep⟩ :=
    exists_actual_inner_refinement_step_with_full_carrier d hd hΛ hεstep hν
  let L : ℝ := max 1 (max σ⁻¹ σB⁻¹)
  have hL1 : 1 ≤ L := le_max_left _ _
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hLA : σ⁻¹ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hLB : σB⁻¹ ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨ξ, hξ, Cpack, hCpack, Ccontent, hCcontent, σ, hσ, hσcap, L, hL1, ?_⟩
  intro n o u hu hstat henergy k hkd
  obtain ⟨T, A, Z, IB, IE, IF, hIB, hIE, hIF, xb, rb, xe, re, xf, rf,
    hT, hZT, hTrect, hA, hZ, hrect, hsymA, hB, hE, hF,
    hFcontent, hBcontent, hEcontent, hcover, hpacking⟩ :=
      hstep o hu hstat henergy k hkd
  have hmono {x : EuclideanSpace ℝ (Fin d)} {r : ℝ}
      (hsym : IsQuantitativelySymmetric hu (k + 1) εstep x r) :
      IsQuantitativelySymmetric hu (k + 1) ε x r := by
    obtain ⟨hr, hsource, P, hP, hscore⟩ := hsym
    exact ⟨hr, hsource, P, hP, hscore.trans_le hstepε⟩
  have hsymAε : ∀ x ∈ A, T.Nonempty ∧ ∃ s : ℝ, 0 < s ∧
      σ * infDist x T ≤ s ∧ s ≤ 1 / 2 ∧
      IsQuantitativelySymmetric hu (k + 1) ε x s := by
    intro x hx
    obtain ⟨hTne, s, hs, hlower, hcap, hsym⟩ := hsymA x hx
    exact ⟨hTne, s, hs, hlower, hcap, hmono hsym⟩
  have hBexclude (i : IB) (t : ℝ) (ht : t ≤ σB * rb i) :
      Disjoint (ball (xb i) (rb i))
        (quantitativeStratumAtScale hu (ball o 1) k ε t) := by
    have hsym : IsQuantitativelySymmetric hu (k + 1) δB (xb i) (2 * rb i) := by
      obtain ⟨hr, hsource, P, hP, hscore⟩ := (hB i).2.2.2
      exact ⟨hr, hsource, P, hP, hscore.trans_le hstepB⟩
    exact hterminal o hu hstat henergy (xb i) (hB i).1
      (hB i).2.1 (hB i).2.2.1 k hsym (ball o 1) ht
  refine ⟨T, A, Z, IB, IE, IF, hIB, hIE, hIF, xb, rb, xe, re, xf, rf,
    hT, hZT, hTrect, hA, hZ, hrect, hsymAε,
    (fun i => ⟨(hB i).1, (hB i).2.1, (hB i).2.2.1, hmono (hB i).2.2.2⟩),
    hE, hF, hFcontent, hBcontent, hEcontent, hcover, hpacking, ?_⟩
  intro x t ht hx
  have hdivA : t / σ ≤ L * t := by
    rw [div_eq_mul_inv]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hLA ht.le
  have hdivB : t / σB ≤ L * t := by
    rw [div_eq_mul_inv]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hLB ht.le
  rcases hcover hx.1 with (((hxA | hxZ) | hxB) | hxE) | hxF
  · obtain ⟨hTne, s, hs, hlower, hcap, hsym⟩ := hsymAε x hxA
    have hprod : σ * infDist x T < t := by
      apply lt_of_not_ge
      intro hts
      exact hx.2 s hs (by linarith only [hcap]) (hts.trans hlower) hsym
    have hdist : infDist x T < t / σ :=
      (lt_div_iff₀ hσ).mpr (by simpa only [mul_comm] using hprod)
    obtain ⟨z, hz, hxz⟩ := (Metric.infDist_lt_iff hTne).mp (hdist.trans_le hdivA)
    exact Or.inl ⟨z, Or.inl hz, hxz⟩
  · exact Or.inl ⟨x, Or.inr (Or.inl (Or.inl (Or.inl hxZ))),
      by simpa only [dist_self] using mul_pos hLpos ht⟩
  · obtain ⟨i, hxi⟩ := mem_iUnion.mp hxB
    have hprod : σB * rb i < t := by
      apply lt_of_not_ge
      intro hts
      exact Set.disjoint_left.mp (hBexclude i t hts) hxi hx
    have hrad : rb i < t / σB :=
      (lt_div_iff₀ hσB).mpr (by simpa only [mul_comm] using hprod)
    exact Or.inl ⟨xb i, Or.inr (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))),
      hxi.trans (hrad.trans_le hdivB)⟩
  · obtain ⟨i, hxi⟩ := mem_iUnion.mp hxE
    by_cases hr : re i ≤ L * t
    · exact Or.inl ⟨xe i, Or.inr (Or.inl (Or.inr ⟨i, rfl⟩)), hxi.trans_le hr⟩
    · exact Or.inr (Or.inl ⟨i, hxi, lt_of_not_ge hr⟩)
  · obtain ⟨i, hxi⟩ := mem_iUnion.mp hxF
    by_cases hr : rf i ≤ L * t
    · exact Or.inl ⟨xf i, Or.inr (Or.inr ⟨i, rfl⟩), hxi.trans_le hr⟩
    · exact Or.inr (Or.inr ⟨i, hxi, lt_of_not_ge hr⟩)

end DeGiorgi
end

end
