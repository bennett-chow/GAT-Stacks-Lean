/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.BlowupSourceBudget
import HarmonicMaps.QuantitativeStratification.SymmetryScaling
import HarmonicMaps.Analysis.Sobolev.EnergyScaling
import HarmonicMaps.QuantitativeStratification.AnnularRegionLocalization
import HarmonicMaps.QuantitativeStratification.LocalRefinementStep

import HarmonicMaps.QuantitativeStratification.FiniteCutoffRefinement

/-!
# The actual inner refinement step on a retained physical child ball

One original-source child witness and one normalized step are used. All centers,
sets, radii, source margins, and energy baselines below are transported by the
same positive affine chart. There is no assumed local cover or recursion datum.
The B/E totals use the same constructed children. Fixed-W selection and infinite
refinement remain separate subsequent steps.
-/

section

open Set Metric MeasureTheory DeGiorgi
open scoped ENNReal NNReal
noncomputable section
namespace DeGiorgi

private theorem innerChild_lipschitz_cover_image
    {d k : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hφ : LipschitzWith K φ)
    (hcover : ∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
      (∀ j, ∃ C : ℝ≥0, LipschitzWith C (f j)) ∧
      (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
        (Z \ ⋃ j, range (f j)) = 0) :
    ∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
      (∀ j, ∃ C : ℝ≥0, LipschitzWith C (f j)) ∧
      (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
        (φ '' Z \ ⋃ j, range (f j)) = 0 := by
  obtain ⟨f, hf, hnull⟩ := hcover
  have hraw := (Measure.sphericalHausdorffMeasure_null_iff k _).mp hnull
  have himage : (Measure.sphericalHausdorffMeasure k :
      Measure (EuclideanSpace ℝ (Fin d))) (φ '' (Z \ ⋃ j, range (f j))) = 0 := by
    apply (Measure.sphericalHausdorffMeasure_null_iff k _).mpr
    apply le_antisymm _ zero_le
    simpa only [hraw, mul_zero] using
      hφ.hausdorffMeasure_image_le (by positivity : (0 : ℝ) ≤ k) (Z \ ⋃ j, range (f j))
  refine ⟨fun j => φ ∘ f j, ?_, le_antisymm ?_ zero_le⟩
  · intro j
    obtain ⟨C, hC⟩ := hf j
    exact ⟨K * C, hφ.comp hC⟩
  · refine (measure_mono ?_).trans_eq himage
    rintro y ⟨⟨z, hz, rfl⟩, hnot⟩
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    intro hmem
    obtain ⟨j, w, hw⟩ := mem_iUnion.mp hmem
    exact hnot (mem_iUnion.mpr ⟨j, w, congrArg φ hw⟩)

/-- An actual small retained original-source ball admits the physical inner
refinement step. Constants are uniform before the map and child are chosen.
The E baseline is exactly the original map's supremum on this child; no
successive baseline-error sum is installed. -/
theorem exists_actual_child_refinement_step_with_content
    (d : ℕ) (hd : 0 < d) {Λ ε ν : ℝ}
    (hΛ : 0 ≤ Λ) (hε : 0 < ε) (hν : 0 < ν) :
    ∃ ξ > (0 : ℝ), ∃ Cpack > (0 : ℝ), ∃ Ccontent > (0 : ℝ),
      ∀ {n : ℕ} (o : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun z => u z j) (ball o 20)),
      IsDomainStationary hu →
      (∫ z in ball o 20, weakEnergyDensity hu z) ≤ Λ →
      ∀ (p : EuclideanSpace ℝ (Fin d)) (R : ℝ),
      0 < R → R ≤ 1 / 32 → (ball p R ∩ ball o 1).Nonempty →
      ∀ k : ℕ, k < d →
      let M := sSup ((fun z => regularizedDirichletEnergy hu z (16 * R)) '' ball p R)
      ball p (20 * R) ⊆ ball o 20 ∧
      ∃ (A Z : Set (EuclideanSpace ℝ (Fin d))) (IB IE IF : Type),
        Countable IB ∧ Countable IE ∧ Countable IF ∧
        ∃ (xb : IB → EuclideanSpace ℝ (Fin d)) (rb : IB → ℝ)
          (xe : IE → EuclideanSpace ℝ (Fin d)) (re : IE → ℝ)
          (xf : IF → EuclideanSpace ℝ (Fin d)) (rf : IF → ℝ),
          A ⊆ ball p R ∧ Z ⊆ ball p R ∧
          (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
            (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
            (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
              (Z \ ⋃ j, range (f j)) = 0) ∧
          (∀ x ∈ A, ∃ s : ℝ, 0 < s ∧ s ≤ R / 2 ∧
            IsQuantitativelySymmetric hu (k + 1) ε x s) ∧
          (∀ i, xb i ∈ ball p (2 * R) ∧ 0 < rb i ∧ rb i ≤ 5 * R ∧
            IsQuantitativelySymmetric hu (k + 1) ε (xb i) (2 * rb i)) ∧
          (∀ i, xe i ∈ ball p (2 * R) ∧ 0 < re i ∧ re i ≤ R / 2 ∧
            dist (xe i) p + 17 * re i ≤ 20 * R ∧
            ball (xe i) (20 * re i) ⊆ ball p (20 * R) ∧
            sSup ((fun z => regularizedDirichletEnergy hu z (16 * re i)) ''
              ball (xe i) (re i)) < M - ξ) ∧
          (∀ i, xf i ∈ ball p (2 * R) ∧ 0 < rf i ∧ rf i ≤ R / 32 ∧
            ball (xf i) (20 * rf i) ⊆ ball p (20 * R)) ∧
          (∑' i, ENNReal.ofReal (rf i) ^ k) <
            ENNReal.ofReal ν * ENNReal.ofReal R ^ k ∧
          (∑' i, ENNReal.ofReal (rb i) ^ k) ≤
            ENNReal.ofReal Ccontent * ENNReal.ofReal R ^ k ∧
          (∑' i, ENNReal.ofReal (re i) ^ k) ≤
            ENNReal.ofReal Ccontent * ENNReal.ofReal R ^ k ∧
          ball p R ⊆ A ∪ Z ∪ (⋃ i, ball (xb i) (rb i)) ∪
            (⋃ i, ball (xe i) (re i)) ∪ ⋃ i, ball (xf i) (rf i) ∧
          ∀ {I : Type} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ),
            Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
            (∀ i, ball (x i) (s i) ⊆ ball p (4 * R)) →
            (∀ i, (ball (x i) (s i / 2) ∩
              (Z ∪ range xb ∪ range xe ∪ range xf)).Nonempty) →
            ∑' i, ENNReal.ofReal (s i) ^ k ≤
              ENNReal.ofReal Cpack * ENNReal.ofReal R ^ k := by
  classical
  have hbudget : 0 ≤ (20 : ℝ) ^ ((d : ℝ) - 2) * Λ :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) hΛ
  obtain ⟨ξ, hξ, Cpack, hCpack, Ccontent, hCcontent, hstep⟩ :=
    exists_actual_inner_refinement_step_with_content d hd hbudget hε hν
  refine ⟨ξ, hξ, Cpack, hCpack, Ccontent, hCcontent, ?_⟩
  intro n o u hu hstat henergy p R hR hRcap hmeet k hkd
  dsimp only
  obtain ⟨hsource, hpull, hvstat, hvenergy, hbaseline, _hbuffer⟩ :=
    hstat.exists_restricted_child_witness_of_small_ball_meets henergy hR hRcap hmeet
  let hv := fun j => ((hu j).compAddSmul p hR.ne').restrict isOpen_ball hpull
  obtain ⟨A, Z, IB, IE, IF, hIB, hIE, hIF, xb, rb, xe, re, xf, rf,
    hA, hZ, hrect, hsymA, hB, hE, hF, hsum, hBsum, hEsum, hcover, hpack⟩ :=
    hstep (0 : EuclideanSpace ℝ (Fin d)) hv hvstat hvenergy k hkd
  let φ := fun z : EuclideanSpace ℝ (Fin d) => p + R • z
  let ψ := fun z : EuclideanSpace ℝ (Fin d) => R⁻¹ • (z - p)
  have hφψ (z : EuclideanSpace ℝ (Fin d)) : φ (ψ z) = z := by
    dsimp only [φ, ψ]
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    abel
  have hψφ (z : EuclideanSpace ℝ (Fin d)) : ψ (φ z) = z := by
    dsimp only [φ, ψ]
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  have hdist (v w : EuclideanSpace ℝ (Fin d)) :
      dist (φ v) (φ w) = R * dist v w := by
    dsimp only [φ]
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hR.le, ← dist_eq_norm]
  have hcenter (v : EuclideanSpace ℝ (Fin d)) : dist (φ v) p = R * dist v 0 := by
    simpa only [φ, smul_zero, add_zero] using hdist v 0
  have hball (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
      φ ⁻¹' ball (φ v) (R * t) = ball v t :=
    Metric.preimage_add_smul_ball p v hR t
  have hballInv (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
      φ ⁻¹' ball v t = ball (ψ v) (t / R) := by
    have ht : R * (t / R) = t := by field_simp
    simpa only [hφψ, ht] using hball (ψ v) (t / R)
  have hmapmem {v w : EuclideanSpace ℝ (Fin d)} {t : ℝ}
      (hv : v ∈ ball w t) : φ v ∈ ball (φ w) (R * t) := by
    change v ∈ φ ⁻¹' ball (φ w) (R * t)
    rwa [hball]
  have hmapzero {v : EuclideanSpace ℝ (Fin d)} {t : ℝ}
      (hv : v ∈ ball 0 t) : φ v ∈ ball p (R * t) := by
    simpa only [φ, smul_zero, add_zero] using hmapmem hv
  have hmapsource {v : EuclideanSpace ℝ (Fin d)} {t : ℝ}
      (hb : ball v t ⊆ ball 0 20) : ball (φ v) (R * t) ⊆ ball p (20 * R) := by
    intro z hz
    have hz' : ψ z ∈ ball v t := by
      rw [← hball]
      change φ (ψ z) ∈ ball (φ v) (R * t)
      rwa [hφψ]
    have hh := hmapzero (hb hz')
    simpa only [hφψ, mul_comm R 20] using hh
  have hsym {v : EuclideanSpace ℝ (Fin d)} {t : ℝ}
      (hs : IsQuantitativelySymmetric hv (k + 1) ε v t) :
      IsQuantitativelySymmetric hu (k + 1) ε (φ v) (R * t) := by
    apply (isQuantitativelySymmetric_compAddSmul_iff hu (k + 1) ε p v hR t).mp
    obtain ⟨ht, hb, P, hP, hscore⟩ := hs
    refine ⟨ht, hb.trans hpull, P, hP, ?_⟩
    simpa only [hv, weakSymmetryEnergy_restrict] using hscore
  have hφLip : LipschitzWith ⟨R, hR.le⟩ φ := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    exact (hdist v w).le
  refine ⟨hsource, φ '' A, φ '' Z, IB, IE, IF, hIB, hIE, hIF,
    φ ∘ xb, fun i => R * rb i, φ ∘ xe, fun i => R * re i,
    φ ∘ xf, fun i => R * rf i, ?_, ?_,
    innerChild_lipschitz_cover_image hφLip hrect,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro z ⟨v, hv, rfl⟩
    simpa only [mul_one] using hmapzero (hA hv)
  · rintro z ⟨v, hv, rfl⟩
    simpa only [mul_one] using hmapzero (hZ hv)
  · rintro z ⟨v, hv, rfl⟩
    obtain ⟨s, hs, hscap, hsymv⟩ := hsymA v hv
    refine ⟨R * s, mul_pos hR hs, ?_, hsym hsymv⟩
    nlinarith only [mul_le_mul_of_nonneg_left hscap hR.le]
  · intro i
    obtain ⟨hb, hrb, hrbcap, hs⟩ := hB i
    refine ⟨?_, mul_pos hR hrb, ?_, ?_⟩
    · simpa only [Function.comp_apply, mul_comm R 2] using hmapzero hb
    · simpa only [mul_comm R 5] using mul_le_mul_of_nonneg_left hrbcap hR.le
    · simpa only [Function.comp_apply, mul_left_comm R 2] using hsym hs
  · intro i
    obtain ⟨he, hre, hrecap, hmargin, hesource, hgap⟩ := hE i
    have hqueries (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ ball (xe i) (re i)) :
        ball z (16 * re i) ⊆ ball 0 20 := by
      apply subset_trans _ hesource
      apply ball_subset_ball'
      have hzdist : dist z (xe i) < re i := hz
      linarith only [hzdist, hre]
    have hscale := sSup_regularizedDirichletEnergy_restrict_compAddSmul
      measurableSet_ball hu p hR isOpen_ball hpull (xe i) (re i)
      (mul_pos (by norm_num : (0 : ℝ) < 16) hre) hqueries
    change sSup ((fun z => regularizedDirichletEnergy hv z (16 * re i)) ''
        ball (xe i) (re i)) = _ at hscale
    rw [hscale, hbaseline] at hgap
    refine ⟨?_, mul_pos hR hre, ?_, ?_, ?_, ?_⟩
    · simpa only [Function.comp_apply, mul_comm R 2] using hmapzero he
    · nlinarith only [mul_le_mul_of_nonneg_left hrecap hR.le]
    · change dist (φ (xe i)) p + 17 * (R * re i) ≤ 20 * R
      rw [hcenter]
      nlinarith only [mul_le_mul_of_nonneg_left hmargin hR.le]
    · simpa only [Function.comp_apply, mul_left_comm R 20] using hmapsource hesource
    · simpa only [Function.comp_apply, φ, mul_left_comm R 16] using hgap
  · intro i
    obtain ⟨hf, hrf, hrfcap, hfsource⟩ := hF i
    refine ⟨?_, mul_pos hR hrf, ?_, ?_⟩
    · simpa only [Function.comp_apply, mul_comm R 2] using hmapzero hf
    · nlinarith only [mul_le_mul_of_nonneg_left hrfcap hR.le]
    · simpa only [Function.comp_apply, mul_left_comm R 20] using hmapsource hfsource
  · simp_rw [ENNReal.ofReal_mul hR.le, mul_pow]
    rw [ENNReal.tsum_mul_left]
    have hRpow : ENNReal.ofReal R ^ k ≠ 0 :=
      pow_ne_zero _ (ENNReal.ofReal_pos.mpr hR).ne'
    have hRfin : ENNReal.ofReal R ^ k ≠ ⊤ := by finiteness
    calc
      ENNReal.ofReal R ^ k * (∑' i, ENNReal.ofReal (rf i) ^ k) =
          (∑' i, ENNReal.ofReal (rf i) ^ k) * ENNReal.ofReal R ^ k := mul_comm _ _
      _ < ENNReal.ofReal ν * ENNReal.ofReal R ^ k :=
        ENNReal.mul_lt_mul_left hRpow hRfin hsum
  · simp_rw [ENNReal.ofReal_mul hR.le, mul_pow]
    rw [ENNReal.tsum_mul_left]
    exact (mul_le_mul' le_rfl hBsum).trans_eq (mul_comm _ _)
  · simp_rw [ENNReal.ofReal_mul hR.le, mul_pow]
    rw [ENNReal.tsum_mul_left]
    exact (mul_le_mul' le_rfl hEsum).trans_eq (mul_comm _ _)
  · intro z hz
    have hz' : ψ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [← hball]
      change φ (ψ z) ∈ ball (φ 0) (R * 1)
      simpa only [hφψ, φ, smul_zero, add_zero, mul_one] using hz
    rcases hcover hz' with (((hAz | hZz) | hBz) | hEz) | hFz
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨ψ z, hAz, hφψ z⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨ψ z, hZz, hφψ z⟩)))
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hBz
      exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i, by
        simpa only [hφψ, Function.comp_apply] using hmapmem hi⟩)))
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hEz
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i, by
        simpa only [hφψ, Function.comp_apply] using hmapmem hi⟩))
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hFz
      exact Or.inr (mem_iUnion.mpr ⟨i, by
        simpa only [hφψ, Function.comp_apply] using hmapmem hi⟩)
  · intro I x s hdisjoint hwindow hmeets
    have hd : Pairwise (fun i j => Disjoint
        (ball (ψ (x i)) (s i / R)) (ball (ψ (x j)) (s j / R))) := by
      intro i j hij
      simpa only [hballInv] using Disjoint.preimage φ (hdisjoint hij)
    have hw : ∀ i, ball (ψ (x i)) (s i / R) ⊆ ball 0 4 := by
      intro i z hz
      have hz' : φ z ∈ ball (x i) (s i) := by
        change z ∈ φ ⁻¹' ball (x i) (s i)
        rwa [hballInv]
      have hh := hwindow i hz'
      rw [← hball (0 : EuclideanSpace ℝ (Fin d)) 4]
      change φ z ∈ ball (φ 0) (R * 4)
      simpa only [φ, smul_zero, add_zero, mul_comm R 4] using hh
    have hm : ∀ i, (ball (ψ (x i)) ((s i / R) / 2) ∩
        (Z ∪ range xb ∪ range xe ∪ range xf)).Nonempty := by
      intro i
      obtain ⟨z, hzi, hz⟩ := hmeets i
      refine ⟨ψ z, ?_, ?_⟩
      · have hh : ψ z ∈ φ ⁻¹' ball (x i) (s i / 2) := by
          change φ (ψ z) ∈ ball (x i) (s i / 2)
          rwa [hφψ]
        rw [hballInv] at hh
        simpa only [div_right_comm (s i) 2 R] using hh
      · rcases hz with ((⟨v, hv, hzv⟩ | ⟨j, hzj⟩) | ⟨j, hzj⟩) | ⟨j, hzj⟩
        · rw [← hzv, hψφ]
          exact Or.inl (Or.inl (Or.inl hv))
        · change φ (xb j) = z at hzj
          rw [← hzj, hψφ]
          exact Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))
        · change φ (xe j) = z at hzj
          rw [← hzj, hψφ]
          exact Or.inl (Or.inr ⟨j, rfl⟩)
        · change φ (xf j) = z at hzj
          rw [← hzj, hψφ]
          exact Or.inr ⟨j, rfl⟩
    have hp := hpack (ψ ∘ x) (fun i => s i / R) hd hw hm
    calc
      (∑' i, ENNReal.ofReal (s i) ^ k) =
          ENNReal.ofReal R ^ k * ∑' i, ENNReal.ofReal (s i / R) ^ k := by
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro i
        rw [← mul_pow, ← ENNReal.ofReal_mul hR.le]
        congr 2
        field_simp
      _ ≤ ENNReal.ofReal R ^ k * ENNReal.ofReal Cpack := mul_le_mul' le_rfl hp
      _ = _ := mul_comm _ _

/-- Forgetting the B/E totals preserves the original physical-child endpoint. -/
theorem exists_actual_child_refinement_step
    (d : ℕ) (hd : 0 < d) {Λ ε ν : ℝ}
    (hΛ : 0 ≤ Λ) (hε : 0 < ε) (hν : 0 < ν) :
    ∃ ξ > (0 : ℝ), ∃ Cpack > (0 : ℝ),
      ∀ {n : ℕ} (o : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun z => u z j) (ball o 20)),
      IsDomainStationary hu →
      (∫ z in ball o 20, weakEnergyDensity hu z) ≤ Λ →
      ∀ (p : EuclideanSpace ℝ (Fin d)) (R : ℝ),
      0 < R → R ≤ 1 / 32 → (ball p R ∩ ball o 1).Nonempty →
      ∀ k : ℕ, k < d →
      let M := sSup ((fun z => regularizedDirichletEnergy hu z (16 * R)) '' ball p R)
      ball p (20 * R) ⊆ ball o 20 ∧
      ∃ (A Z : Set (EuclideanSpace ℝ (Fin d))) (IB IE IF : Type),
        Countable IB ∧ Countable IE ∧ Countable IF ∧
        ∃ (xb : IB → EuclideanSpace ℝ (Fin d)) (rb : IB → ℝ)
          (xe : IE → EuclideanSpace ℝ (Fin d)) (re : IE → ℝ)
          (xf : IF → EuclideanSpace ℝ (Fin d)) (rf : IF → ℝ),
          A ⊆ ball p R ∧ Z ⊆ ball p R ∧
          (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
            (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
            (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
              (Z \ ⋃ j, range (f j)) = 0) ∧
          (∀ x ∈ A, ∃ s : ℝ, 0 < s ∧ s ≤ R / 2 ∧
            IsQuantitativelySymmetric hu (k + 1) ε x s) ∧
          (∀ i, xb i ∈ ball p (2 * R) ∧ 0 < rb i ∧
            IsQuantitativelySymmetric hu (k + 1) ε (xb i) (2 * rb i)) ∧
          (∀ i, xe i ∈ ball p (2 * R) ∧ 0 < re i ∧ re i ≤ R / 2 ∧
            dist (xe i) p + 17 * re i ≤ 20 * R ∧
            ball (xe i) (20 * re i) ⊆ ball p (20 * R) ∧
            sSup ((fun z => regularizedDirichletEnergy hu z (16 * re i)) ''
              ball (xe i) (re i)) < M - ξ) ∧
          (∀ i, xf i ∈ ball p (2 * R) ∧ 0 < rf i ∧ rf i ≤ R / 32 ∧
            ball (xf i) (20 * rf i) ⊆ ball p (20 * R)) ∧
          (∑' i, ENNReal.ofReal (rf i) ^ k) <
            ENNReal.ofReal ν * ENNReal.ofReal R ^ k ∧
          ball p R ⊆ A ∪ Z ∪ (⋃ i, ball (xb i) (rb i)) ∪
            (⋃ i, ball (xe i) (re i)) ∪ ⋃ i, ball (xf i) (rf i) ∧
          ∀ {I : Type} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ),
            Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
            (∀ i, ball (x i) (s i) ⊆ ball p (4 * R)) →
            (∀ i, (ball (x i) (s i / 2) ∩
              (Z ∪ range xb ∪ range xe ∪ range xf)).Nonempty) →
            ∑' i, ENNReal.ofReal (s i) ^ k ≤
              ENNReal.ofReal Cpack * ENNReal.ofReal R ^ k := by
  obtain ⟨ξ, hξ, Cpack, hCpack, Ccontent, hCcontent, hstep⟩ :=
    exists_actual_child_refinement_step_with_content d hd hΛ hε hν
  refine ⟨ξ, hξ, Cpack, hCpack, ?_⟩
  intro n o u hu hstat henergy p R hR hRcap hmeet k hkd
  obtain ⟨hsource, A, Z, IB, IE, IF, hIB, hIE, hIF, xb, rb, xe, re, xf, rf,
    hA, hZ, hrect, hsymA, hB, hE, hF, hFsum, hBsum, hEsum, hcover, hpacking⟩ :=
    hstep o hu hstat henergy p R hR hRcap hmeet k hkd
  exact ⟨hsource, A, Z, IB, IE, IF, hIB, hIE, hIF, xb, rb, xe, re, xf, rf,
    hA, hZ, hrect, hsymA,
    (fun i => ⟨(hB i).1, (hB i).2.1, (hB i).2.2.2⟩),
    hE, hF, hFsum, hcover, hpacking⟩

end DeGiorgi
end

end

section
/-!
# Restriction of the actual child refinement to one fixed target

One actual child step is called. E/F labels are restricted to their balls meeting
W ∩ V; A/Z are intersected with that same fixed set. B labels are unchanged.
No local-cover, content, baseline or packing conclusion is an input.
The initial root ball has its own normalized step; this small-child theorem
requires R ≤ 1/32 and is not an application to the root radius one.
-/

open Set Metric MeasureTheory DeGiorgi
open scoped ENNReal NNReal
noncomputable section
namespace DeGiorgi

/-- Keep the SAME target W ∩ V through inner F refinement. The target need not
be measurable. Retained E/F balls meet it, while their original-map baselines,
source windows, total contents and mixed packing are inherited unchanged. -/
theorem exists_actual_child_refinement_step_on_fixed_target
    (d : ℕ) (hd : 0 < d) {Λ ε ν : ℝ}
    (hΛ : 0 ≤ Λ) (hε : 0 < ε) (hν : 0 < ν) :
    ∃ ξ > (0 : ℝ), ∃ Cpack > (0 : ℝ), ∃ Ccontent > (0 : ℝ),
      ∀ {n : ℕ} (o : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun z => u z j) (ball o 20)),
      IsDomainStationary hu →
      (∫ z in ball o 20, weakEnergyDensity hu z) ≤ Λ →
      ∀ (W V : Set (EuclideanSpace ℝ (Fin d))), W ⊆ ball o 1 →
      ∀ (p : EuclideanSpace ℝ (Fin d)) (R : ℝ),
      0 < R → R ≤ 1 / 32 → (ball p R ∩ (W ∩ V)).Nonempty →
      ∀ k : ℕ, k < d →
      let M := sSup ((fun z => regularizedDirichletEnergy hu z (16 * R)) '' ball p R)
      ball p (20 * R) ⊆ ball o 20 ∧
      ∃ (A Z : Set (EuclideanSpace ℝ (Fin d))) (IB IE IF : Type),
        Countable IB ∧ Countable IE ∧ Countable IF ∧
        ∃ (xb : IB → EuclideanSpace ℝ (Fin d)) (rb : IB → ℝ)
          (xe : IE → EuclideanSpace ℝ (Fin d)) (re : IE → ℝ)
          (xf : IF → EuclideanSpace ℝ (Fin d)) (rf : IF → ℝ),
          A ⊆ ball p R ∩ (W ∩ V) ∧ Z ⊆ ball p R ∩ (W ∩ V) ∧
          (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
            (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
            (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
              (Z \ ⋃ j, range (f j)) = 0) ∧
          (∀ x ∈ A, ∃ s : ℝ, 0 < s ∧ s ≤ R / 2 ∧
            IsQuantitativelySymmetric hu (k + 1) ε x s) ∧
          (∀ i, xb i ∈ ball p (2 * R) ∧ 0 < rb i ∧ rb i ≤ 5 * R ∧
            IsQuantitativelySymmetric hu (k + 1) ε (xb i) (2 * rb i)) ∧
          (∀ i, xe i ∈ ball p (2 * R) ∧ 0 < re i ∧ re i ≤ R / 2 ∧
            dist (xe i) p + 17 * re i ≤ 20 * R ∧
            ball (xe i) (20 * re i) ⊆ ball p (20 * R) ∧
            sSup ((fun z => regularizedDirichletEnergy hu z (16 * re i)) ''
              ball (xe i) (re i)) < M - ξ) ∧
          (∀ i, xf i ∈ ball p (2 * R) ∧ 0 < rf i ∧ rf i ≤ R / 32 ∧
            ball (xf i) (20 * rf i) ⊆ ball p (20 * R)) ∧
          (∑' i, ENNReal.ofReal (rf i) ^ k) <
            ENNReal.ofReal ν * ENNReal.ofReal R ^ k ∧
          (∑' i, ENNReal.ofReal (rb i) ^ k) ≤
            ENNReal.ofReal Ccontent * ENNReal.ofReal R ^ k ∧
          (∑' i, ENNReal.ofReal (re i) ^ k) ≤
            ENNReal.ofReal Ccontent * ENNReal.ofReal R ^ k ∧
          (∀ i, (ball (xe i) (re i) ∩ (W ∩ V)).Nonempty) ∧
          (∀ i, (ball (xf i) (rf i) ∩ (W ∩ V)).Nonempty) ∧
          (W ∩ V) ∩ ball p R ⊆ A ∪ Z ∪ (⋃ i, ball (xb i) (rb i)) ∪
            (⋃ i, ball (xe i) (re i)) ∪ ⋃ i, ball (xf i) (rf i) ∧
          ∀ {I : Type} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ),
            Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
            (∀ i, ball (x i) (s i) ⊆ ball p (4 * R)) →
            (∀ i, (ball (x i) (s i / 2) ∩
              (Z ∪ range xb ∪ range xe ∪ range xf)).Nonempty) →
            ∑' i, ENNReal.ofReal (s i) ^ k ≤
              ENNReal.ofReal Cpack * ENNReal.ofReal R ^ k := by
  classical
  obtain ⟨ξ, hξ, Cpack, hCpack, Ccontent, hCcontent, hstep⟩ :=
    exists_actual_child_refinement_step_with_content d hd hΛ hε hν
  refine ⟨ξ, hξ, Cpack, hCpack, Ccontent, hCcontent, ?_⟩
  intro n o u hu hstat henergy W V hW p R hR hRcap hmeet k hkd
  have hmeetOriginal : (ball p R ∩ ball o 1).Nonempty := by
    obtain ⟨x, hxp, hxW, hxV⟩ := hmeet
    exact ⟨x, hxp, hW hxW⟩
  obtain ⟨hsource, A, Z, IB, IE, IF, hIB, hIE, hIF, xb, rb, xe, re, xf, rf,
    hA, hZ, hrect, hsymA, hB, hE, hF, hFsum, hBsum, hEsum, hcover, hpacking⟩ :=
    hstep o hu hstat henergy p R hR hRcap hmeetOriginal k hkd
  let : Countable IB := hIB
  let : Countable IE := hIE
  let : Countable IF := hIF
  let JE := {i : IE // (ball (xe i) (re i) ∩ (W ∩ V)).Nonempty}
  let JF := {i : IF // (ball (xf i) (rf i) ∩ (W ∩ V)).Nonempty}
  have hFsum' : (∑' i : JF, ENNReal.ofReal (rf i.1) ^ k) <
      ENNReal.ofReal ν * ENNReal.ofReal R ^ k := by
    exact (ENNReal.tsum_comp_le_tsum_of_injective
      (Subtype.val_injective : Function.Injective (fun i : JF => i.1))
      (fun i : IF => ENNReal.ofReal (rf i) ^ k)).trans_lt hFsum
  have hEsum' : (∑' i : JE, ENNReal.ofReal (re i.1) ^ k) ≤
      ENNReal.ofReal Ccontent * ENNReal.ofReal R ^ k := by
    exact (ENNReal.tsum_comp_le_tsum_of_injective
      (Subtype.val_injective : Function.Injective (fun i : JE => i.1))
      (fun i : IE => ENNReal.ofReal (re i) ^ k)).trans hEsum
  refine ⟨hsource, A ∩ (W ∩ V), Z ∩ (W ∩ V), IB, JE, JF,
    inferInstance, inferInstance, inferInstance, xb, rb,
    (fun i => xe i.1), (fun i => re i.1), (fun i => xf i.1), (fun i => rf i.1),
    ?_, ?_, ?_, ?_, hB, (fun i => hE i.1), (fun i => hF i.1),
    hFsum', hBsum, hEsum', (fun i => i.2), (fun i => i.2), ?_, ?_⟩
  · intro x hx
    exact ⟨hA hx.1, hx.2⟩
  · intro x hx
    exact ⟨hZ hx.1, hx.2⟩
  · obtain ⟨f, hf, hnull⟩ := hrect
    refine ⟨f, hf, le_antisymm ?_ zero_le⟩
    have hsub : (Z ∩ (W ∩ V)) \ ⋃ j, range (f j) ⊆ Z \ ⋃ j, range (f j) :=
      fun _ hx => ⟨hx.1.1, hx.2⟩
    exact (measure_mono hsub).trans_eq hnull
  · intro x hx
    exact hsymA x hx.1
  · intro x hx
    rcases hcover hx.2 with (((hxA | hxZ) | hxB) | hxE) | hxF
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hxA, hx.1⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hxZ, hx.1⟩)))
    · exact Or.inl (Or.inl (Or.inr hxB))
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hxE
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i, x, hi, hx.1⟩, hi⟩))
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hxF
      exact Or.inr (mem_iUnion.mpr ⟨⟨i, x, hi, hx.1⟩, hi⟩)
  · intro I x s hdisjoint hwindow hmeets
    apply hpacking x s hdisjoint hwindow
    intro i
    obtain ⟨z, hzi, hz⟩ := hmeets i
    refine ⟨z, hzi, ?_⟩
    rcases hz with ((hzZ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · exact Or.inl (Or.inl (Or.inl hzZ.1))
    · exact Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))
    · exact Or.inl (Or.inr ⟨j.1, rfl⟩)
    · exact Or.inr ⟨j.1, rfl⟩

end DeGiorgi
end

end

section
/-!
# Finite-cutoff routing on one actual physical child

One actual restricted child witness and one normalized construction
are used. Every set, terminal label, source margin and baseline is transported
by that same affine chart. The original failure cutoff becomes t/R and returns
to the same physical t. Fixed-parent rebasing and recursive packing are separate.

The image-cover lemma is shared with the existing physical refinement.
-/

open Set Metric MeasureTheory DeGiorgi
open scoped ENNReal NNReal Pointwise
noncomputable section
namespace DeGiorgi

/-- A literal small original-source ball has a physical finite-cutoff routing
construction. All constants are uniform before the map, proper rank and child.
The full carrier and all terminal labels are transported together; original
failure at t is used through the actual restricted witness at cutoff t/R. -/
theorem exists_actual_finite_cutoff_child_refinement_step
    (d : ℕ) (hd : 0 < d) {Λ ε ν : ℝ}
    (hΛ : 0 ≤ Λ) (hε : 0 < ε) (hν : 0 < ν) :
    ∃ ξ > (0 : ℝ), ∃ Cpack > (0 : ℝ), ∃ Ccontent > (0 : ℝ),
      ∃ σ > (0 : ℝ), σ ≤ 1 / 8 ∧ ∃ L : ℝ, 1 ≤ L ∧
      ∀ {n : ℕ} (o : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun z => u z j) (ball o 20)),
      IsDomainStationary hu →
      (∫ z in ball o 20, weakEnergyDensity hu z) ≤ Λ →
      ∀ (p : EuclideanSpace ℝ (Fin d)) (R : ℝ),
      0 < R → R ≤ 1 / 32 → (ball p R ∩ ball o 1).Nonempty →
      ∀ k : ℕ, k < d →
      let M := sSup ((fun z => regularizedDirichletEnergy hu z (16 * R)) '' ball p R)
      ball p (20 * R) ⊆ ball o 20 ∧
      ∃ (T A Z : Set (EuclideanSpace ℝ (Fin d))) (IB IE IF : Type),
        Countable IB ∧ Countable IE ∧ Countable IF ∧
        ∃ (xb : IB → EuclideanSpace ℝ (Fin d)) (rb : IB → ℝ)
          (xe : IE → EuclideanSpace ℝ (Fin d)) (re : IE → ℝ)
          (xf : IF → EuclideanSpace ℝ (Fin d)) (rf : IF → ℝ),
          T ⊆ ball p (2 * R) ∧ Z ⊆ T ∧
          (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
            (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
            (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
              (T \ ⋃ j, range (f j)) = 0) ∧
          A ⊆ ball p R ∧ Z ⊆ ball p R ∧
          (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
            (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
            (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
              (Z \ ⋃ j, range (f j)) = 0) ∧
          (∀ x ∈ A, T.Nonempty ∧ ∃ s : ℝ, 0 < s ∧
            σ * infDist x T ≤ s ∧ s ≤ R / 2 ∧
            IsQuantitativelySymmetric hu (k + 1) ε x s) ∧
          (∀ i, xb i ∈ ball p (2 * R) ∧ 0 < rb i ∧ rb i ≤ 5 * R ∧
            IsQuantitativelySymmetric hu (k + 1) ε (xb i) (2 * rb i)) ∧
          (∀ i, xe i ∈ ball p (2 * R) ∧ 0 < re i ∧ re i ≤ R / 2 ∧
            dist (xe i) p + 17 * re i ≤ 20 * R ∧
            ball (xe i) (20 * re i) ⊆ ball p (20 * R) ∧
            sSup ((fun z => regularizedDirichletEnergy hu z (16 * re i)) ''
              ball (xe i) (re i)) < M - ξ) ∧
          (∀ i, xf i ∈ ball p (2 * R) ∧ 0 < rf i ∧ rf i ≤ R / 32 ∧
            ball (xf i) (20 * rf i) ⊆ ball p (20 * R)) ∧
          (∑' i, ENNReal.ofReal (rf i) ^ k) <
            ENNReal.ofReal ν * ENNReal.ofReal R ^ k ∧
          (∑' i, ENNReal.ofReal (rb i) ^ k) ≤
            ENNReal.ofReal Ccontent * ENNReal.ofReal R ^ k ∧
          (∑' i, ENNReal.ofReal (re i) ^ k) ≤
            ENNReal.ofReal Ccontent * ENNReal.ofReal R ^ k ∧
          ball p R ⊆ A ∪ Z ∪ (⋃ i, ball (xb i) (rb i)) ∪
            (⋃ i, ball (xe i) (re i)) ∪ ⋃ i, ball (xf i) (rf i) ∧
          (∀ {I : Type} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ),
            Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
            (∀ i, ball (x i) (s i) ⊆ ball p (4 * R)) →
            (∀ i, (ball (x i) (s i / 2) ∩
              (T ∪ (Z ∪ range xb ∪ range xe ∪ range xf))).Nonempty) →
            ∑' i, ENNReal.ofReal (s i) ^ k ≤
              ENNReal.ofReal Cpack * ENNReal.ofReal R ^ k) ∧
          ∀ (x : EuclideanSpace ℝ (Fin d)) (t : ℝ), 0 < t → x ∈ ball p R →
            x ∈ quantitativeStratumAtScale hu (ball o 1) k ε t →
            (∃ z ∈ T ∪ (Z ∪ range xb ∪ range xe ∪ range xf), dist x z < L * t) ∨
              (∃ i, x ∈ ball (xe i) (re i) ∧ L * t < re i) ∨
              ∃ i, x ∈ ball (xf i) (rf i) ∧ L * t < rf i := by
  classical
  have hbudget : 0 ≤ (20 : ℝ) ^ ((d : ℝ) - 2) * Λ :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) hΛ
  obtain ⟨ξ, hξ, Cpack, hCpack, Ccontent, hCcontent, σ, hσ, hσcap, L, hL, hstep⟩ :=
    exists_actual_finite_cutoff_refinement_step d hd hbudget hε hν
  refine ⟨ξ, hξ, Cpack, hCpack, Ccontent, hCcontent, σ, hσ, hσcap, L, hL, ?_⟩
  intro n o u hu hstat henergy p R hR hRcap hmeet k hkd
  dsimp only
  obtain ⟨hsource, hpull, hvstat, hvenergy, hbaseline, _hbuffer⟩ :=
    hstat.exists_restricted_child_witness_of_small_ball_meets henergy hR hRcap hmeet
  let hv := fun j => ((hu j).compAddSmul p hR.ne').restrict isOpen_ball hpull
  obtain ⟨T, A, Z, IB, IE, IF, hIB, hIE, hIF, xb, rb, xe, re, xf, rf,
    hT, hZT, hTrect, hA, hZ, hrect, hsymA, hB, hE, hF,
    hsum, hBsum, hEsum, hcover, hpack, hroute⟩ :=
    hstep (0 : EuclideanSpace ℝ (Fin d)) hv hvstat hvenergy k hkd
  let φ := fun z : EuclideanSpace ℝ (Fin d) => p + R • z
  let ψ := fun z : EuclideanSpace ℝ (Fin d) => R⁻¹ • (z - p)
  have hφψ (z : EuclideanSpace ℝ (Fin d)) : φ (ψ z) = z := by
    dsimp only [φ, ψ]
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    abel
  have hψφ (z : EuclideanSpace ℝ (Fin d)) : ψ (φ z) = z := by
    dsimp only [φ, ψ]
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  have hdist (v w : EuclideanSpace ℝ (Fin d)) :
      dist (φ v) (φ w) = R * dist v w := by
    dsimp only [φ]
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hR.le, ← dist_eq_norm]
  have hcenter (v : EuclideanSpace ℝ (Fin d)) : dist (φ v) p = R * dist v 0 := by
    simpa only [φ, smul_zero, add_zero] using hdist v 0
  have hball (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
      φ ⁻¹' ball (φ v) (R * t) = ball v t :=
    Metric.preimage_add_smul_ball p v hR t
  have hballInv (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
      φ ⁻¹' ball v t = ball (ψ v) (t / R) := by
    have ht : R * (t / R) = t := by field_simp
    simpa only [hφψ, ht] using hball (ψ v) (t / R)
  have hmapmem {v w : EuclideanSpace ℝ (Fin d)} {t : ℝ}
      (hv : v ∈ ball w t) : φ v ∈ ball (φ w) (R * t) := by
    change v ∈ φ ⁻¹' ball (φ w) (R * t)
    rwa [hball]
  have hmapzero {v : EuclideanSpace ℝ (Fin d)} {t : ℝ}
      (hv : v ∈ ball 0 t) : φ v ∈ ball p (R * t) := by
    simpa only [φ, smul_zero, add_zero] using hmapmem hv
  have hmapsource {v : EuclideanSpace ℝ (Fin d)} {t : ℝ}
      (hb : ball v t ⊆ ball 0 20) : ball (φ v) (R * t) ⊆ ball p (20 * R) := by
    intro z hz
    have hz' : ψ z ∈ ball v t := by
      rw [← hball]
      change φ (ψ z) ∈ ball (φ v) (R * t)
      rwa [hφψ]
    have hh := hmapzero (hb hz')
    simpa only [hφψ, mul_comm R 20] using hh
  have hsym {v : EuclideanSpace ℝ (Fin d)} {t : ℝ}
      (hs : IsQuantitativelySymmetric hv (k + 1) ε v t) :
      IsQuantitativelySymmetric hu (k + 1) ε (φ v) (R * t) := by
    apply (isQuantitativelySymmetric_compAddSmul_iff hu (k + 1) ε p v hR t).mp
    obtain ⟨ht, hb, P, hP, hscore⟩ := hs
    refine ⟨ht, hb.trans hpull, P, hP, ?_⟩
    simpa only [hv, weakSymmetryEnergy_restrict] using hscore
  have hφLip : LipschitzWith ⟨R, hR.le⟩ φ := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    exact (hdist v w).le
  have hInfDist (v : EuclideanSpace ℝ (Fin d)) :
      infDist (φ v) (φ '' T) = R * infDist v T := by
    have hset : φ '' T = (fun w => p + w) '' ((fun w => R • w) '' T) := by
      exact (Set.image_image (fun w => p + w) (fun w => R • w) T).symm
    have hadd : Isometry (fun w : EuclideanSpace ℝ (Fin d) => p + w) := by
      apply isometry_iff_dist_eq.mpr
      intro v w
      simp only [dist_eq_norm, add_sub_add_left_eq_sub]
    rw [hset]
    change infDist ((fun w => p + w) (R • v))
      ((fun w => p + w) '' ((fun w => R • w) '' T)) = _
    rw [Metric.infDist_image hadd]
    simpa only [Set.image_smul, Real.norm_of_nonneg hR.le] using
      infDist_smul₀ hR.ne' T v
  have hQimage : φ '' (T ∪ (Z ∪ range xb ∪ range xe ∪ range xf)) =
      φ '' T ∪ (φ '' Z ∪ range (φ ∘ xb) ∪ range (φ ∘ xe) ∪ range (φ ∘ xf)) := by
    simp only [Set.image_union, Set.range_comp]
  refine ⟨hsource, φ '' T, φ '' A, φ '' Z, IB, IE, IF, hIB, hIE, hIF,
    φ ∘ xb, fun i => R * rb i, φ ∘ xe, fun i => R * re i,
    φ ∘ xf, fun i => R * rf i, ?_, ?_,
    innerChild_lipschitz_cover_image hφLip hTrect, ?_, ?_,
    innerChild_lipschitz_cover_image hφLip hrect,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro z ⟨v, hv, rfl⟩
    simpa only [mul_comm R 2] using hmapzero (hT hv)
  · exact Set.image_mono hZT
  · rintro z ⟨v, hv, rfl⟩
    simpa only [mul_one] using hmapzero (hA hv)
  · rintro z ⟨v, hv, rfl⟩
    simpa only [mul_one] using hmapzero (hZ hv)
  · rintro z ⟨v, hv, rfl⟩
    obtain ⟨hTne, s, hs, hlower, hscap, hsymv⟩ := hsymA v hv
    refine ⟨hTne.image φ, R * s, mul_pos hR hs, ?_, ?_, hsym hsymv⟩
    · calc
        σ * infDist (φ v) (φ '' T) = R * (σ * infDist v T) := by
          rw [hInfDist]
          ring
        _ ≤ R * s := mul_le_mul_of_nonneg_left hlower hR.le
    · nlinarith only [mul_le_mul_of_nonneg_left hscap hR.le]
  · intro i
    obtain ⟨hb, hrb, hrbcap, hs⟩ := hB i
    refine ⟨?_, mul_pos hR hrb, ?_, ?_⟩
    · simpa only [Function.comp_apply, mul_comm R 2] using hmapzero hb
    · simpa only [mul_comm R 5] using mul_le_mul_of_nonneg_left hrbcap hR.le
    · simpa only [Function.comp_apply, mul_left_comm R 2] using hsym hs
  · intro i
    obtain ⟨he, hre, hrecap, hmargin, hesource, hgap⟩ := hE i
    have hqueries (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ ball (xe i) (re i)) :
        ball z (16 * re i) ⊆ ball 0 20 := by
      apply subset_trans _ hesource
      apply ball_subset_ball'
      have hzdist : dist z (xe i) < re i := hz
      linarith only [hzdist, hre]
    have hscale := sSup_regularizedDirichletEnergy_restrict_compAddSmul
      measurableSet_ball hu p hR isOpen_ball hpull (xe i) (re i)
      (mul_pos (by norm_num : (0 : ℝ) < 16) hre) hqueries
    change sSup ((fun z => regularizedDirichletEnergy hv z (16 * re i)) ''
        ball (xe i) (re i)) = _ at hscale
    rw [hscale, hbaseline] at hgap
    refine ⟨?_, mul_pos hR hre, ?_, ?_, ?_, ?_⟩
    · simpa only [Function.comp_apply, mul_comm R 2] using hmapzero he
    · nlinarith only [mul_le_mul_of_nonneg_left hrecap hR.le]
    · change dist (φ (xe i)) p + 17 * (R * re i) ≤ 20 * R
      rw [hcenter]
      nlinarith only [mul_le_mul_of_nonneg_left hmargin hR.le]
    · simpa only [Function.comp_apply, mul_left_comm R 20] using hmapsource hesource
    · simpa only [Function.comp_apply, φ, mul_left_comm R 16] using hgap
  · intro i
    obtain ⟨hf, hrf, hrfcap, hfsource⟩ := hF i
    refine ⟨?_, mul_pos hR hrf, ?_, ?_⟩
    · simpa only [Function.comp_apply, mul_comm R 2] using hmapzero hf
    · nlinarith only [mul_le_mul_of_nonneg_left hrfcap hR.le]
    · simpa only [Function.comp_apply, mul_left_comm R 20] using hmapsource hfsource
  · simp_rw [ENNReal.ofReal_mul hR.le, mul_pow]
    rw [ENNReal.tsum_mul_left]
    have hRpow : ENNReal.ofReal R ^ k ≠ 0 :=
      pow_ne_zero _ (ENNReal.ofReal_pos.mpr hR).ne'
    have hRfin : ENNReal.ofReal R ^ k ≠ ⊤ := by finiteness
    calc
      ENNReal.ofReal R ^ k * (∑' i, ENNReal.ofReal (rf i) ^ k) =
          (∑' i, ENNReal.ofReal (rf i) ^ k) * ENNReal.ofReal R ^ k := mul_comm _ _
      _ < ENNReal.ofReal ν * ENNReal.ofReal R ^ k :=
        ENNReal.mul_lt_mul_left hRpow hRfin hsum
  · simp_rw [ENNReal.ofReal_mul hR.le, mul_pow]
    rw [ENNReal.tsum_mul_left]
    exact (mul_le_mul' le_rfl hBsum).trans_eq (mul_comm _ _)
  · simp_rw [ENNReal.ofReal_mul hR.le, mul_pow]
    rw [ENNReal.tsum_mul_left]
    exact (mul_le_mul' le_rfl hEsum).trans_eq (mul_comm _ _)
  · intro z hz
    have hz' : ψ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [← hball]
      change φ (ψ z) ∈ ball (φ 0) (R * 1)
      simpa only [hφψ, φ, smul_zero, add_zero, mul_one] using hz
    rcases hcover hz' with (((hAz | hZz) | hBz) | hEz) | hFz
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨ψ z, hAz, hφψ z⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨ψ z, hZz, hφψ z⟩)))
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hBz
      exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i, by
        simpa only [hφψ, Function.comp_apply] using hmapmem hi⟩)))
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hEz
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i, by
        simpa only [hφψ, Function.comp_apply] using hmapmem hi⟩))
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hFz
      exact Or.inr (mem_iUnion.mpr ⟨i, by
        simpa only [hφψ, Function.comp_apply] using hmapmem hi⟩)
  · intro I x s hdisjoint hwindow hmeets
    have hd : Pairwise (fun i j => Disjoint
        (ball (ψ (x i)) (s i / R)) (ball (ψ (x j)) (s j / R))) := by
      intro i j hij
      simpa only [hballInv] using Disjoint.preimage φ (hdisjoint hij)
    have hw : ∀ i, ball (ψ (x i)) (s i / R) ⊆ ball 0 4 := by
      intro i z hz
      have hz' : φ z ∈ ball (x i) (s i) := by
        change z ∈ φ ⁻¹' ball (x i) (s i)
        rwa [hballInv]
      have hh := hwindow i hz'
      rw [← hball (0 : EuclideanSpace ℝ (Fin d)) 4]
      change φ z ∈ ball (φ 0) (R * 4)
      simpa only [φ, smul_zero, add_zero, mul_comm R 4] using hh
    have hm : ∀ i, (ball (ψ (x i)) ((s i / R) / 2) ∩
        (T ∪ (Z ∪ range xb ∪ range xe ∪ range xf))).Nonempty := by
      intro i
      obtain ⟨z, hzi, hz⟩ := hmeets i
      refine ⟨ψ z, ?_, ?_⟩
      · have hh : ψ z ∈ φ ⁻¹' ball (x i) (s i / 2) := by
          change φ (ψ z) ∈ ball (x i) (s i / 2)
          rwa [hφψ]
        rw [hballInv] at hh
        simpa only [div_right_comm (s i) 2 R] using hh
      · have hzimage : z ∈ φ '' (T ∪ (Z ∪ range xb ∪ range xe ∪ range xf)) :=
          hQimage.symm ▸ hz
        obtain ⟨v, hv, rfl⟩ := hzimage
        simpa only [hψφ] using hv
    have hp := hpack (ψ ∘ x) (fun i => s i / R) hd hw hm
    calc
      (∑' i, ENNReal.ofReal (s i) ^ k) =
          ENNReal.ofReal R ^ k * ∑' i, ENNReal.ofReal (s i / R) ^ k := by
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro i
        rw [← mul_pow, ← ENNReal.ofReal_mul hR.le]
        congr 2
        field_simp
      _ ≤ ENNReal.ofReal R ^ k * ENNReal.ofReal Cpack := mul_le_mul' le_rfl hp
      _ = _ := mul_comm _ _
  · intro x t ht hxchild hx
    have hR1 : R ≤ 1 := by linarith only [hRcap]
    have htrans := preimage_quantitativeStratumAtScale_subset_restrict_compAddSmul
      hu (ball o 1) k ε t p hR hR1 isOpen_ball hpull
    have hxtrans : ψ x ∈ quantitativeStratumAtScale hv
        (φ ⁻¹' ball o 1) k ε (t / R) := by
      apply htrans
      change φ (ψ x) ∈ quantitativeStratumAtScale hu (ball o 1) k ε t
      rwa [hφψ]
    have hxunit : ψ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [← hball]
      change φ (ψ x) ∈ ball (φ 0) (R * 1)
      simpa only [hφψ, φ, smul_zero, add_zero, mul_one] using hxchild
    have hxlocal : ψ x ∈ quantitativeStratumAtScale hv
        (ball (0 : EuclideanSpace ℝ (Fin d)) 1) k ε (t / R) :=
      ⟨hxunit, hxtrans.2⟩
    have hLt : R * (L * (t / R)) = L * t := by field_simp
    rcases hroute (ψ x) (t / R) (div_pos ht hR) hxlocal with
      ⟨z, hz, hxz⟩ | ⟨i, hxi, hlarge⟩ | ⟨i, hxi, hlarge⟩
    · refine Or.inl ⟨φ z, hQimage ▸ ⟨z, hz, rfl⟩, ?_⟩
      calc
        dist x (φ z) = dist (φ (ψ x)) (φ z) := by rw [hφψ]
        _ = R * dist (ψ x) z := hdist _ _
        _ < R * (L * (t / R)) := mul_lt_mul_of_pos_left hxz hR
        _ = L * t := hLt
    · refine Or.inr (Or.inl ⟨i, ?_, ?_⟩)
      · simpa only [hφψ, Function.comp_apply] using hmapmem hxi
      · have hh := mul_lt_mul_of_pos_left hlarge hR
        rwa [hLt] at hh
    · refine Or.inr (Or.inr ⟨i, ?_, ?_⟩)
      · simpa only [hφψ, Function.comp_apply] using hmapmem hxi
      · have hh := mul_lt_mul_of_pos_left hlarge hR
        rwa [hLt] at hh

end DeGiorgi
end

end
