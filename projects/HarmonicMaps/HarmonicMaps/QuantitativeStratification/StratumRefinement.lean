/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.Strata
import HarmonicMaps.Analysis.Sobolev.BlowupSourceBudget
import HarmonicMaps.Analysis.Sobolev.RegularizedBaseline
import HarmonicMaps.QuantitativeStratification.ChildRefinement
import HarmonicMaps.QuantitativeStratification.DefiniteScaleSymmetry


/-!
# An actual child cover of one fixed quantitative stratum

The local symmetry tolerance is chosen
before the map and child. One actual fixed-target step is used; its A and B
pieces are excluded by actual tested symmetry, leaving the same Z/E/F data.
No local cover, packing, or global refinement conclusion is an input.
-/

section

open Set Metric MeasureTheory DeGiorgi
open scoped ENNReal NNReal
noncomputable section
namespace DeGiorgi

/-- A fixed subset of the original all-positive-scale quantitative stratum has
an actual Z/E/F child cover. All children retained for further refinement meet
that SAME target. The E baseline remains the original map's local supremum. -/
theorem exists_actual_stratum_child_refinement_step
    (d : ℕ) (hd : 0 < d) {Λ ε ν : ℝ}
    (hΛ : 0 ≤ Λ) (hε : 0 < ε) (hν : 0 < ν) :
    ∃ ξ > (0 : ℝ), ∃ Cpack > (0 : ℝ), ∃ Ccontent > (0 : ℝ),
      ∀ {n : ℕ} (o : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun z => u z j) (ball o 20)),
      IsDomainStationary hu →
      (∫ z in ball o 20, weakEnergyDensity hu z) ≤ Λ →
      ∀ k : ℕ, k < d →
      ∀ (W V : Set (EuclideanSpace ℝ (Fin d))),
      W ⊆ quantitativeStratum hu (ball o 1) k ε →
      ∀ (p : EuclideanSpace ℝ (Fin d)) (R : ℝ),
      0 < R → R ≤ 1 / 32 → (ball p R ∩ (W ∩ V)).Nonempty →
      let M := sSup ((fun z => regularizedDirichletEnergy hu z (16 * R)) '' ball p R)
      ball p (20 * R) ⊆ ball o 20 ∧
      ∃ (Z : Set (EuclideanSpace ℝ (Fin d))) (IE IF : Type),
        Countable IE ∧ Countable IF ∧
        ∃ (xe : IE → EuclideanSpace ℝ (Fin d)) (re : IE → ℝ)
          (xf : IF → EuclideanSpace ℝ (Fin d)) (rf : IF → ℝ),
          Z ⊆ ball p R ∩ (W ∩ V) ∧
          (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
            (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
            (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
              (Z \ ⋃ j, range (f j)) = 0) ∧
          (∀ i, xe i ∈ ball p (2 * R) ∧ 0 < re i ∧ re i ≤ R / 2 ∧
            dist (xe i) p + 17 * re i ≤ 20 * R ∧
            ball (xe i) (20 * re i) ⊆ ball p (20 * R) ∧
            sSup ((fun z => regularizedDirichletEnergy hu z (16 * re i)) ''
              ball (xe i) (re i)) < M - ξ) ∧
          (∀ i, xf i ∈ ball p (2 * R) ∧ 0 < rf i ∧ rf i ≤ R / 32 ∧
            ball (xf i) (20 * rf i) ⊆ ball p (20 * R)) ∧
          (∑' i, ENNReal.ofReal (rf i) ^ k) <
            ENNReal.ofReal ν * ENNReal.ofReal R ^ k ∧
          (∑' i, ENNReal.ofReal (re i) ^ k) ≤
            ENNReal.ofReal Ccontent * ENNReal.ofReal R ^ k ∧
          (∀ i, (ball (xe i) (re i) ∩ (W ∩ V)).Nonempty) ∧
          (∀ i, (ball (xf i) (rf i) ∩ (W ∩ V)).Nonempty) ∧
          (W ∩ V) ∩ ball p R ⊆ Z ∪ (⋃ i, ball (xe i) (re i)) ∪
            ⋃ i, ball (xf i) (rf i) ∧
          ∀ {I : Type} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ),
            Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
            (∀ i, ball (x i) (s i) ⊆ ball p (4 * R)) →
            (∀ i, (ball (x i) (s i / 2) ∩
              (Z ∪ range xe ∪ range xf)).Nonempty) →
            ∑' i, ENNReal.ofReal (s i) ^ k ≤
              ENNReal.ofReal Cpack * ENNReal.ofReal R ^ k := by
  classical
  obtain ⟨σ, hσ, δ, hδ, _hσcap, hexclude⟩ :=
    exists_original_source_terminal_ball_stratum_exclusion d hd Λ ε hε
  let εlocal := min δ ε
  have hlocal : 0 < εlocal := lt_min hδ hε
  obtain ⟨ξ, hξ, Cpack, hCpack, Ccontent, hCcontent, hstep⟩ :=
    exists_actual_child_refinement_step_on_fixed_target d hd hΛ hlocal hν
  refine ⟨ξ, hξ, Cpack, hCpack, Ccontent, hCcontent, ?_⟩
  intro n o u hu hstat henergy k hkd W V hW p R hR hRcap hmeet
  have hWunit : W ⊆ ball o 1 := fun _ hx => (hW hx).1
  obtain ⟨hsource, A, Z, IB, IE, IF, hIB, hIE, hIF, xb, rb, xe, re, xf, rf,
    hA, hZ, hrect, hsymA, hB, hE, hF, hFsum, hBsum, hEsum,
    hEmeet, hFmeet, hcover, hpacking⟩ :=
    hstep o hu hstat henergy W V hWunit p R hR hRcap hmeet k hkd
  have hmono {x : EuclideanSpace ℝ (Fin d)} {s e e' : ℝ}
      (hsym : IsQuantitativelySymmetric hu (k + 1) e x s) (he : e ≤ e') :
      IsQuantitativelySymmetric hu (k + 1) e' x s := by
    obtain ⟨hs, hball, P, hP, hscore⟩ := hsym
    exact ⟨hs, hball, P, hP, hscore.trans_le he⟩
  have hnoA {x : EuclideanSpace ℝ (Fin d)} (hxW : x ∈ W) : x ∉ A := by
    intro hxA
    obtain ⟨s, hs, hsR, hsym⟩ := hsymA x hxA
    have hs1 : s < 1 := by linarith only [hsR, hRcap]
    exact (hW hxW).2 s hs hs1 (hmono hsym (min_le_right δ ε))
  have hpo : dist p o < 1 + R := by
    obtain ⟨w, hwp, hwW, _hwV⟩ := hmeet
    have hpw : dist p w < R := by simpa only [mem_ball, dist_comm] using hwp
    have hwo : dist w o < 1 := hWunit hwW
    have ht := dist_triangle p w o
    linarith only [hpw, hwo, ht]
  have hnoB (i : IB) : Disjoint (ball (xb i) (rb i)) W := by
    obtain ⟨hxb, hrb, hrbcap, hsym⟩ := hB i
    have hbo : xb i ∈ ball o 2 := by
      have hxp : dist (xb i) p < 2 * R := hxb
      have ht := dist_triangle (xb i) p o
      change dist (xb i) o < 2
      linarith only [hxp, ht, hpo, hRcap]
    have hrb5 : rb i ≤ 5 := by linarith only [hrbcap, hRcap]
    have hdisjoint := hexclude o hu hstat henergy (xb i) hbo hrb hrb5 k
      (hmono hsym (min_le_left δ ε)) (ball o 1) (t := 0) (mul_pos hσ hrb).le
    rw [quantitativeStratumAtScale_zero] at hdisjoint
    exact hdisjoint.mono_right hW
  refine ⟨hsource, Z, IE, IF, hIE, hIF, xe, re, xf, rf,
    hZ, hrect, hE, hF, hFsum, hEsum, hEmeet, hFmeet, ?_, ?_⟩
  · intro x hx
    rcases hcover hx with (((hxA | hxZ) | hxB) | hxE) | hxF
    · exact (hnoA hx.1.1 hxA).elim
    · exact Or.inl (Or.inl hxZ)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hxB
      exact (Set.disjoint_left.mp (hnoB i) hi hx.1.1).elim
    · exact Or.inl (Or.inr hxE)
    · exact Or.inr hxF
  · intro I x s hdisjoint hwindow hmeets
    apply hpacking x s hdisjoint hwindow
    intro i
    obtain ⟨z, hzi, hz⟩ := hmeets i
    refine ⟨z, hzi, ?_⟩
    rcases hz with (hzZ | hzE) | hzF
    · exact Or.inl (Or.inl (Or.inl hzZ))
    · exact Or.inl (Or.inr hzE)
    · exact Or.inr hzF

end DeGiorgi
end

end

section
/-!
# Actual one-step refinement with one fixed outer energy parent

The local step is
called once on the actual original witness. Its E outputs are compared directly
with one fixed outer parent; no error is accumulated along an F ancestry.
The same W intersect the same parent is retained for all potential F states.
-/

open Set Metric MeasureTheory DeGiorgi
open scoped ENNReal NNReal
noncomputable section
namespace DeGiorgi

private theorem fixedParent_integral_energy_blowup_one
    {d n : ℕ} {o : EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)) :
    (∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 20, weakEnergyDensity (fun j =>
      (hu j).compAddSmul o (by norm_num : (1 : ℝ) ≠ 0)) z) =
        ∫ z in ball o 20, weakEnergyDensity hu z := by
  simp_rw [weakEnergyDensity_compAddSmul]
  have hp : (fun z => o + (1 : ℝ) • z) ⁻¹' ball o 20 =
      ball (0 : EuclideanSpace ℝ (Fin d)) 20 := by
    simpa only [smul_zero, add_zero, one_mul] using
      preimage_add_smul_ball o (0 : EuclideanSpace ℝ (Fin d))
        (by norm_num : (0 : ℝ) < 1) 20
  simp only [one_pow, one_mul]
  rw [← hp, integral_comp_add_smul volume (weakEnergyDensity hu) o (by norm_num)]
  simp only [one_pow, inv_one, abs_one, one_smul]

/-- One actual refinement step on any admissible state of a fixed outer parent.
The root may be the original unit ball; every other outer parent is small and
meets W. The radius cap is chosen after the local gap, before the map. All local
outputs, their original-map baseline, and their provenance are retained, while
each E ball gains a strict gap from the SAME fixed outer parent. -/
theorem exists_actual_stratum_fixed_parent_refinement_step
    (d : ℕ) (hd : 0 < d) {Λ ε ν : ℝ}
    (hΛ : 0 ≤ Λ) (hε : 0 < ε) (hν : 0 < ν) :
    ∃ ξ > (0 : ℝ), ∃ Cpack > (0 : ℝ), ∃ Ccontent > (0 : ℝ),
      ∃ χ > (0 : ℝ), χ ≤ 1 / 64 ∧
      ∀ {n : ℕ} (o : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun z => u z j) (ball o 20)),
      IsDomainStationary hu →
      (∫ z in ball o 20, weakEnergyDensity hu z) ≤ Λ →
      ∀ k : ℕ, k < d →
      ∀ W : Set (EuclideanSpace ℝ (Fin d)),
      W ⊆ quantitativeStratum hu (ball o 1) k ε →
      ∀ (p : EuclideanSpace ℝ (Fin d)) (R : ℝ),
      0 < R → (R ≤ 1 / 32 ∨ (p = o ∧ R = 1)) →
      (ball p R ∩ W).Nonempty →
      ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ),
      0 < r → r ≤ χ * R → (ball a r ∩ (W ∩ ball p R)).Nonempty →
      let M := sSup ((fun z => regularizedDirichletEnergy hu z (16 * r)) '' ball a r)
      let Mparent := sSup ((fun z => regularizedDirichletEnergy hu z (16 * R)) '' ball p R)
      ball a (20 * r) ⊆ ball o 20 ∧
      ∃ (Z : Set (EuclideanSpace ℝ (Fin d))) (IE IF : Type),
        Countable IE ∧ Countable IF ∧
        ∃ (xe : IE → EuclideanSpace ℝ (Fin d)) (re : IE → ℝ)
          (xf : IF → EuclideanSpace ℝ (Fin d)) (rf : IF → ℝ),
          Z ⊆ ball a r ∩ (W ∩ ball p R) ∧
          (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
            (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
            (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
              (Z \ ⋃ j, range (f j)) = 0) ∧
          (∀ i, xe i ∈ ball a (2 * r) ∧ 0 < re i ∧ re i ≤ r / 2 ∧
            dist (xe i) a + 17 * re i ≤ 20 * r ∧
            ball (xe i) (20 * re i) ⊆ ball a (20 * r) ∧
            sSup ((fun z => regularizedDirichletEnergy hu z (16 * re i)) ''
              ball (xe i) (re i)) < M - ξ) ∧
          (∀ i, xf i ∈ ball a (2 * r) ∧ 0 < rf i ∧ rf i ≤ r / 32 ∧
            ball (xf i) (20 * rf i) ⊆ ball a (20 * r)) ∧
          (∑' i, ENNReal.ofReal (rf i) ^ k) <
            ENNReal.ofReal ν * ENNReal.ofReal r ^ k ∧
          (∑' i, ENNReal.ofReal (re i) ^ k) ≤
            ENNReal.ofReal Ccontent * ENNReal.ofReal r ^ k ∧
          (∀ i, (ball (xe i) (re i) ∩ (W ∩ ball p R)).Nonempty) ∧
          (∀ i, (ball (xf i) (rf i) ∩ (W ∩ ball p R)).Nonempty) ∧
          (W ∩ ball p R) ∩ ball a r ⊆ Z ∪ (⋃ i, ball (xe i) (re i)) ∪
            ⋃ i, ball (xf i) (rf i) ∧
          (∀ i, re i ≤ R / 32 ∧ ball (xe i) (20 * re i) ⊆ ball p (2 * R) ∧
            sSup ((fun z => regularizedDirichletEnergy hu z (16 * re i)) ''
              ball (xe i) (re i)) < Mparent - min ξ 1 / 2) ∧
          (∀ i, rf i ≤ χ * R) ∧
          ∀ {I : Type} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ),
            Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
            (∀ i, ball (x i) (s i) ⊆ ball a (4 * r)) →
            (∀ i, (ball (x i) (s i / 2) ∩
              (Z ∪ range xe ∪ range xf)).Nonempty) →
            ∑' i, ENNReal.ofReal (s i) ^ k ≤
              ENNReal.ofReal Cpack * ENNReal.ofReal r ^ k := by
  classical
  obtain ⟨ξ, hξ, Cpack, hCpack, Ccontent, hCcontent, hstep⟩ :=
    exists_actual_stratum_child_refinement_step d hd hΛ hε hν
  let B : ℝ := max (Λ + 1) ((20 : ℝ) ^ ((d : ℝ) - 2) * Λ)
  let ξsmall : ℝ := min ξ 1
  have hξsmall : 0 < ξsmall := lt_min hξ (by norm_num)
  have hB : 0 ≤ B := hΛ.trans ((by linarith : Λ ≤ Λ + 1).trans (le_max_left _ _))
  let χ : ℝ := min (1 / 64)
    (ξsmall / (2 * (4 * (16 : ℝ) ^ (1 - (d : ℝ)) * B + 1)))
  have hχ : 0 < χ := by dsimp only [χ]; positivity
  have hχcap : χ ≤ 1 / 64 := min_le_left _ _
  refine ⟨ξ, hξ, Cpack, hCpack, Ccontent, hCcontent, χ, hχ, hχcap, ?_⟩
  intro n o u hu hstat henergy k hkd W hW p R hR hparent hparentMeet a r hr hrχ hmeet
  have hWunit : W ⊆ ball o 1 := fun _ hx => (hW hx).1
  have hR1 : R ≤ 1 := by
    rcases hparent with hsmall | ⟨_, hone⟩
    · linarith only [hsmall]
    · rw [hone]
  have hr64 : r ≤ R / 64 := by
    have hh := hrχ.trans (mul_le_mul_of_nonneg_right hχcap hR.le)
    linarith only [hh]
  have hr32 : r ≤ 1 / 32 := by linarith only [hr64, hR1]
  have hparentBudget : ball p (20 * R) ⊆ ball o 20 ∧
      (∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 20,
        weakEnergyDensity (fun j => (hu j).compAddSmul p hR.ne') z) ≤ B := by
    rcases hparent with hsmall | ⟨rfl, rfl⟩
    · have hmeetOriginal : (ball p R ∩ ball o 1).Nonempty := by
        obtain ⟨z, hzp, hzW⟩ := hparentMeet
        exact ⟨z, hzp, hWunit hzW⟩
      obtain ⟨hsource, _hpull, _hstat, hbound, _hbaseline, _hbuffer⟩ :=
        hstat.exists_restricted_child_witness_of_small_ball_meets
          henergy hR hsmall hmeetOriginal
      refine ⟨hsource, ?_⟩
      have hb : (∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 20,
          weakEnergyDensity (fun j => (hu j).compAddSmul p hR.ne') z) ≤
            (20 : ℝ) ^ ((d : ℝ) - 2) * Λ := by
        simpa only [weakEnergyDensity_restrict] using hbound
      exact hb.trans (le_max_right _ _)
    · refine ⟨by simpa only [mul_one] using
        (Subset.rfl : ball p 20 ⊆ ball p 20), ?_⟩
      rw [fixedParent_integral_energy_blowup_one]
      exact henergy.trans ((by linarith : Λ ≤ Λ + 1).trans (le_max_left _ _))
  have hmeetParent : (ball a r ∩ ball p R).Nonempty := by
    obtain ⟨z, hzx, _hzW, hzp⟩ := hmeet
    exact ⟨z, hzx, hzp⟩
  have hsize : r / R ≤ min (1 / 64)
      (ξsmall / (2 * (4 * (16 : ℝ) ^ (1 - (d : ℝ)) * B + 1))) := by
    apply (div_le_iff₀ hR).mpr
    exact hrχ
  obtain ⟨hsource, Z, IE, IF, hIE, hIF, xe, re, xf, rf,
    hZ, hrect, hE, hF, hFsum, hEsum, hEmeet, hFmeet, hcover, hpacking⟩ :=
    hstep o hu hstat henergy k hkd W (ball p R) hW a r hr hr32 hmeet
  have hEparent (i : IE) : re i ≤ R / 32 ∧
      ball (xe i) (20 * re i) ⊆ ball p (2 * R) ∧
      sSup ((fun z => regularizedDirichletEnergy hu z (16 * re i)) ''
        ball (xe i) (re i)) <
        sSup ((fun z => regularizedDirichletEnergy hu z (16 * R)) '' ball p R) -
          min ξ 1 / 2 := by
    have he := hE i
    have hh := hstat.parent_baseline_gap_and_child_source measurableSet_ball p hR
      hparentBudget.1 hparentBudget.2 hr hsize hmeetParent he.2.1 he.2.2.2.1
      (min_le_left ξ 1) he.2.2.2.2.2
    exact ⟨hh.2.1, hh.2.2.1, hh.2.2.2.2⟩
  have hFstate (i : IF) : rf i ≤ χ * R := by
    have hf := (hF i).2.2.1
    have hlocal : rf i ≤ r := by linarith only [hf, hr]
    exact hlocal.trans hrχ
  exact ⟨hsource, Z, IE, IF, hIE, hIF, xe, re, xf, rf,
    hZ, hrect, hE, hF, hFsum, hEsum,
    hEmeet, hFmeet, hcover, hEparent, hFstate, hpacking⟩

end DeGiorgi
end

end

section
/-!
# Finite-cutoff routing relative to one fixed original energy parent

W is any subset
of the original unit ball. The full carrier and all original terminal markers
are retained as charges. Only recursive E/F alternatives are filtered by
meeting the SAME W intersect the SAME parent; deleting their other centers
would invalidate possible near charges. The original local and parent energy
baselines are both retained. No all-positive-scale stratum premise is imposed.

The original parent-budget identity is shared with the all-scale refinement.
-/

open Set Metric MeasureTheory DeGiorgi
open scoped ENNReal NNReal
noncomputable section
namespace DeGiorgi

/-- One actual finite-cutoff refinement at a small state of a fixed outer
parent. The original unit parent is allowed; its states are still small.
The retained E/F subtypes meet the fixed target, while the charge set keeps
all original markers. Constants and the relative state cap precede the map. -/
theorem exists_actual_finite_cutoff_fixed_parent_step
    (d : ℕ) (hd : 0 < d) {Λ ε ν : ℝ}
    (hΛ : 0 ≤ Λ) (hε : 0 < ε) (hν : 0 < ν) :
    ∃ ξ > (0 : ℝ), ∃ Cpack > (0 : ℝ), ∃ Ccontent > (0 : ℝ),
      ∃ σ > (0 : ℝ), σ ≤ 1 / 8 ∧ ∃ L : ℝ, 1 ≤ L ∧
      ∃ χ > (0 : ℝ), χ ≤ 1 / 64 ∧
      ∀ {n : ℕ} (o : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun z => u z j) (ball o 20)),
      IsDomainStationary hu →
      (∫ z in ball o 20, weakEnergyDensity hu z) ≤ Λ →
      ∀ k : ℕ, k < d →
      ∀ W : Set (EuclideanSpace ℝ (Fin d)), W ⊆ ball o 1 →
      ∀ (p : EuclideanSpace ℝ (Fin d)) (R : ℝ),
      0 < R → (R ≤ 1 / 32 ∨ (p = o ∧ R = 1)) →
      (ball p R ∩ W).Nonempty →
      ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ),
      0 < r → r ≤ χ * R → (ball a r ∩ (W ∩ ball p R)).Nonempty →
      let M := sSup ((fun z => regularizedDirichletEnergy hu z (16 * r)) '' ball a r)
      let Mparent :=
        sSup ((fun z => regularizedDirichletEnergy hu z (16 * R)) '' ball p R)
      ball a (20 * r) ⊆ ball o 20 ∧
      ∃ (T A Z : Set (EuclideanSpace ℝ (Fin d))) (IB IE IF : Type),
        Countable IB ∧ Countable IE ∧ Countable IF ∧
        ∃ (xb : IB → EuclideanSpace ℝ (Fin d)) (rb : IB → ℝ)
          (xe : IE → EuclideanSpace ℝ (Fin d)) (re : IE → ℝ)
          (xf : IF → EuclideanSpace ℝ (Fin d)) (rf : IF → ℝ),
          T ⊆ ball a (2 * r) ∧ Z ⊆ T ∧
          (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
            (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
            (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
              (T \ ⋃ j, range (f j)) = 0) ∧
          A ⊆ ball a r ∧ Z ⊆ ball a r ∧
          (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
            (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
            (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
              (Z \ ⋃ j, range (f j)) = 0) ∧
          (∀ x ∈ A, T.Nonempty ∧ ∃ s : ℝ, 0 < s ∧
            σ * infDist x T ≤ s ∧ s ≤ r / 2 ∧
            IsQuantitativelySymmetric hu (k + 1) ε x s) ∧
          (∀ i, xb i ∈ ball a (2 * r) ∧ 0 < rb i ∧ rb i ≤ 5 * r ∧
            IsQuantitativelySymmetric hu (k + 1) ε (xb i) (2 * rb i)) ∧
          (∀ i, xe i ∈ ball a (2 * r) ∧ 0 < re i ∧ re i ≤ r / 2 ∧
            dist (xe i) a + 17 * re i ≤ 20 * r ∧
            ball (xe i) (20 * re i) ⊆ ball a (20 * r) ∧
            sSup ((fun z => regularizedDirichletEnergy hu z (16 * re i)) ''
              ball (xe i) (re i)) < M - ξ) ∧
          (∀ i, xf i ∈ ball a (2 * r) ∧ 0 < rf i ∧ rf i ≤ r / 32 ∧
            ball (xf i) (20 * rf i) ⊆ ball a (20 * r)) ∧
          (∑' i, ENNReal.ofReal (rf i) ^ k) <
            ENNReal.ofReal ν * ENNReal.ofReal r ^ k ∧
          (∑' i, ENNReal.ofReal (rb i) ^ k) ≤
            ENNReal.ofReal Ccontent * ENNReal.ofReal r ^ k ∧
          (∑' i, ENNReal.ofReal (re i) ^ k) ≤
            ENNReal.ofReal Ccontent * ENNReal.ofReal r ^ k ∧
          ball a r ⊆ A ∪ Z ∪ (⋃ i, ball (xb i) (rb i)) ∪
            (⋃ i, ball (xe i) (re i)) ∪ ⋃ i, ball (xf i) (rf i) ∧
          (∀ {I : Type} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ),
            Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
            (∀ i, ball (x i) (s i) ⊆ ball a (4 * r)) →
            (∀ i, (ball (x i) (s i / 2) ∩
              (T ∪ (Z ∪ range xb ∪ range xe ∪ range xf))).Nonempty) →
            ∑' i, ENNReal.ofReal (s i) ^ k ≤
              ENNReal.ofReal Cpack * ENNReal.ofReal r ^ k) ∧
          ((W ∩ ball p R) ∩ ball a r ⊆ A ∪ Z ∪ (⋃ i, ball (xb i) (rb i)) ∪
            (⋃ i : {i : IE // (ball (xe i) (re i) ∩ (W ∩ ball p R)).Nonempty},
              ball (xe i.1) (re i.1)) ∪
            ⋃ i : {i : IF // (ball (xf i) (rf i) ∩ (W ∩ ball p R)).Nonempty},
              ball (xf i.1) (rf i.1)) ∧
          (∀ i, re i ≤ R / 32 ∧ ball (xe i) (20 * re i) ⊆ ball p (2 * R) ∧
            sSup ((fun z => regularizedDirichletEnergy hu z (16 * re i)) ''
              ball (xe i) (re i)) < Mparent - min ξ 1 / 2) ∧
          (∀ i, rf i ≤ χ * R) ∧
          ∀ (x : EuclideanSpace ℝ (Fin d)) (t : ℝ), 0 < t →
            x ∈ W ∩ ball p R → x ∈ ball a r →
            x ∈ quantitativeStratumAtScale hu (ball o 1) k ε t →
            (∃ z ∈ T ∪ (Z ∪ range xb ∪ range xe ∪ range xf), dist x z < L * t) ∨
              (∃ i : {i : IE // (ball (xe i) (re i) ∩ (W ∩ ball p R)).Nonempty},
                x ∈ ball (xe i.1) (re i.1) ∧ L * t < re i.1) ∨
              ∃ i : {i : IF // (ball (xf i) (rf i) ∩ (W ∩ ball p R)).Nonempty},
                x ∈ ball (xf i.1) (rf i.1) ∧ L * t < rf i.1 := by
  classical
  obtain ⟨ξ, hξ, Cpack, hCpack, Ccontent, hCcontent, σ, hσ, hσcap, L, hL, hstep⟩ :=
    exists_actual_finite_cutoff_child_refinement_step d hd hΛ hε hν
  let B : ℝ := max (Λ + 1) ((20 : ℝ) ^ ((d : ℝ) - 2) * Λ)
  let ξsmall : ℝ := min ξ 1
  have hξsmall : 0 < ξsmall := lt_min hξ (by norm_num)
  have hB : 0 ≤ B := hΛ.trans ((by linarith : Λ ≤ Λ + 1).trans (le_max_left _ _))
  let χ : ℝ := min (1 / 64)
    (ξsmall / (2 * (4 * (16 : ℝ) ^ (1 - (d : ℝ)) * B + 1)))
  have hχ : 0 < χ := by dsimp only [χ]; positivity
  have hχcap : χ ≤ 1 / 64 := min_le_left _ _
  refine ⟨ξ, hξ, Cpack, hCpack, Ccontent, hCcontent,
    σ, hσ, hσcap, L, hL, χ, hχ, hχcap, ?_⟩
  intro n o u hu hstat henergy k hkd W hW p R hR hparent hparentMeet a r hr hrχ hmeet
  have hWunit : W ⊆ ball o 1 := hW
  have hR1 : R ≤ 1 := by
    rcases hparent with hsmall | ⟨_, hone⟩
    · linarith only [hsmall]
    · rw [hone]
  have hr64 : r ≤ R / 64 := by
    have hh := hrχ.trans (mul_le_mul_of_nonneg_right hχcap hR.le)
    linarith only [hh]
  have hr32 : r ≤ 1 / 32 := by linarith only [hr64, hR1]
  have hparentBudget : ball p (20 * R) ⊆ ball o 20 ∧
      (∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 20,
        weakEnergyDensity (fun j => (hu j).compAddSmul p hR.ne') z) ≤ B := by
    rcases hparent with hsmall | ⟨rfl, rfl⟩
    · have hmeetOriginal : (ball p R ∩ ball o 1).Nonempty := by
        obtain ⟨z, hzp, hzW⟩ := hparentMeet
        exact ⟨z, hzp, hWunit hzW⟩
      obtain ⟨hsource, _hpull, _hstat, hbound, _hbaseline, _hbuffer⟩ :=
        hstat.exists_restricted_child_witness_of_small_ball_meets
          henergy hR hsmall hmeetOriginal
      refine ⟨hsource, ?_⟩
      have hb : (∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 20,
          weakEnergyDensity (fun j => (hu j).compAddSmul p hR.ne') z) ≤
            (20 : ℝ) ^ ((d : ℝ) - 2) * Λ := by
        simpa only [weakEnergyDensity_restrict] using hbound
      exact hb.trans (le_max_right _ _)
    · refine ⟨by simpa only [mul_one] using
        (Subset.rfl : ball p 20 ⊆ ball p 20), ?_⟩
      rw [fixedParent_integral_energy_blowup_one]
      exact henergy.trans ((by linarith : Λ ≤ Λ + 1).trans (le_max_left _ _))
  have hmeetParent : (ball a r ∩ ball p R).Nonempty := by
    obtain ⟨z, hzx, _hzW, hzp⟩ := hmeet
    exact ⟨z, hzx, hzp⟩
  have hsize : r / R ≤ min (1 / 64)
      (ξsmall / (2 * (4 * (16 : ℝ) ^ (1 - (d : ℝ)) * B + 1))) := by
    apply (div_le_iff₀ hR).mpr
    exact hrχ
  have hmeetOriginal : (ball a r ∩ ball o 1).Nonempty := by
    obtain ⟨z, hza, hzW, _hzp⟩ := hmeet
    exact ⟨z, hza, hW hzW⟩
  obtain ⟨hsource, T, A, Z, IB, IE, IF, hIB, hIE, hIF,
    xb, rb, xe, re, xf, rf, hT, hZT, hTrect, hA, hZ, hrect,
    hsymA, hBballs, hE, hF, hFsum, hBsum, hEsum, hcover, hpacking, hroute⟩ :=
    hstep o hu hstat henergy a r hr hr32 hmeetOriginal k hkd
  have hEparent (i : IE) : re i ≤ R / 32 ∧
      ball (xe i) (20 * re i) ⊆ ball p (2 * R) ∧
      sSup ((fun z => regularizedDirichletEnergy hu z (16 * re i)) ''
        ball (xe i) (re i)) <
        sSup ((fun z => regularizedDirichletEnergy hu z (16 * R)) '' ball p R) -
          min ξ 1 / 2 := by
    have he := hE i
    have hh := hstat.parent_baseline_gap_and_child_source measurableSet_ball p hR
      hparentBudget.1 hparentBudget.2 hr hsize hmeetParent he.2.1 he.2.2.2.1
      (min_le_left ξ 1) he.2.2.2.2.2
    exact ⟨hh.2.1, hh.2.2.1, hh.2.2.2.2⟩
  have hFstate (i : IF) : rf i ≤ χ * R := by
    have hf := (hF i).2.2.1
    have hlocal : rf i ≤ r := by linarith only [hf, hr]
    exact hlocal.trans hrχ
  refine ⟨hsource, T, A, Z, IB, IE, IF, hIB, hIE, hIF,
    xb, rb, xe, re, xf, rf, hT, hZT, hTrect, hA, hZ, hrect,
    hsymA, hBballs, hE, hF, hFsum, hBsum, hEsum, hcover, hpacking,
    ?_, hEparent, hFstate, ?_⟩
  · intro x hx
    rcases hcover hx.2 with (((hxA | hxZ) | hxB) | hxE) | hxF
    · exact Or.inl (Or.inl (Or.inl (Or.inl hxA)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hxZ)))
    · exact Or.inl (Or.inl (Or.inr hxB))
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hxE
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i, x, hi, hx.1⟩, hi⟩))
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hxF
      exact Or.inr (mem_iUnion.mpr ⟨⟨i, x, hi, hx.1⟩, hi⟩)
  · intro x t ht hxS hxa hx
    rcases hroute x t ht hxa hx with hnear | ⟨i, hxi, hlarge⟩ | ⟨i, hxi, hlarge⟩
    · exact Or.inl hnear
    · exact Or.inr (Or.inl ⟨⟨i, x, hxi, hxS⟩, hxi, hlarge⟩)
    · exact Or.inr (Or.inr ⟨⟨i, x, hxi, hxS⟩, hxi, hlarge⟩)

end DeGiorgi
end

end
