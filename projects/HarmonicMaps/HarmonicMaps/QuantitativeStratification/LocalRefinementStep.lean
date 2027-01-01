/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.AnnularRegionLocalization
import HarmonicMaps.Analysis.Normed.FiniteCenterPacking

import HarmonicMaps.LinearAlgebra.AffineSubspace

/-!
# Actual local refinement retaining the full carrier

Extraction from ONE localized three-way producer call. The annular
branch retains the actual raw complement and full radius-two carrier, including
positive cutoff, together with its zero-carrier subset. The new primary retains
the quantitative lower localization scale and full-carrier mixed packing. The output
supplies genuine local cover, query margins, exceptional contraction, terminal
content and mixed packing, rather than postulating the hypotheses of a refinement theorem.

Source: Chapter9 `l:annular_decomp:first_covering_lemma` and
`l:annular_decomp:cumulative_baseline_conditional`, working V114.
-/

section

open Set Metric MeasureTheory DeGiorgi
open scoped ENNReal NNReal
noncomputable section
namespace DeGiorgi

private theorem innerStep_symmetry_mono
    {d n k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω}
    {a : EuclideanSpace ℝ (Fin d)} {r ε ε' : ℝ}
    (h : IsQuantitativelySymmetric hu k ε a r) (hε : ε ≤ ε') :
    IsQuantitativelySymmetric hu k ε' a r := by
  obtain ⟨hr, hb, P, hP, hs⟩ := h
  exact ⟨hr, hb, P, hP, hs.trans_le hε⟩

/-- One actual local construction retaining its full truncated carrier, the
quantitative lower symmetry scale on the raw complement, and mixed packing
against the full carrier and terminal centers. The other two branches have
empty carrier and complement. No input mass or localization conclusion is used. -/
theorem exists_actual_inner_refinement_step_with_full_carrier
    (d : ℕ) (hd : 0 < d) {Λ ε ν : ℝ}
    (hΛ : 0 ≤ Λ) (hε : 0 < ε) (hν : 0 < ν) :
    ∃ ξ > (0 : ℝ), ∃ Cpack > (0 : ℝ), ∃ Ccontent > (0 : ℝ),
      ∃ σ > (0 : ℝ), σ ≤ 1 / 8 ∧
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
          ∀ {I : Type} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ),
            Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
            (∀ i, ball (x i) (s i) ⊆ ball o 4) →
            (∀ i, (ball (x i) (s i / 2) ∩
              (T ∪ (Z ∪ range xb ∪ range xe ∪ range xf))).Nonempty) →
            ∑' i, ENNReal.ofReal (s i) ^ k ≤ ENNReal.ofReal Cpack := by
  classical
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
  have hFpos : 0 < F := by dsimp only [F]; positivity
  let εann := ε / (3 * F * ((2 : ℝ) ^ (d + 1) * F))
  have hεann : 0 < εann := div_pos hε (by positivity)
  have htol : 3 * (F * ((2 : ℝ) ^ (d + 1) * (F * εann))) = ε := by
    calc
      _ = (3 * F * ((2 : ℝ) ^ (d + 1) * F)) *
          (ε / (3 * F * ((2 : ℝ) ^ (d + 1) * F))) := by
        dsimp only [εann]
        ring
      _ = ε := mul_div_cancel₀ ε (by positivity)
  obtain ⟨M₁, M₂, hparameters⟩ :=
    exists_fixed_cutoff_bounds_original_source_first_gram_annular_data_rectifiable_localized d hd
  obtain ⟨σ, hσ, hσcap, hparameters⟩ := hparameters Λ hΛ ε hε
  obtain ⟨α, C_local, Ncolor, g, η, h, ξ, C, b, ξ_local, Cmarker,
    hα, hαcap, hC_local, hNcolor, hg, hη, hh, hξ, hC, hb, hbg,
    hξ_local, hCmarker, hcases⟩ := hparameters (δann := 1) (εann := εann)
      (ν := ν) (by norm_num) hεann hν
  let r₀ : ℝ := (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128
  let Couter : ℝ := 2 * (163840000 * (1 + 4 * (49 / 64 : ℝ) / r₀)) ^ d
  have hCouter : 0 < Couter := by dsimp only [Couter, r₀]; positivity
  let Cpack := (C + 1) * (4 : ℝ) ^ d + Cmarker + Couter
  have hCpack : 0 < Cpack := by dsimp only [Cpack]; positivity
  have hfirst (k : ℕ) (hk : k ≤ d) : C * (4 : ℝ) ^ k ≤ Cpack := by
    have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hk
    dsimp only [Cpack]
    nlinarith only [mul_le_mul_of_nonneg_left hp hC.le, hCmarker, hCouter,
      pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) d]
  have hsingle (k : ℕ) (hk : k ≤ d) : (4 : ℝ) ^ k ≤ Cpack := by
    have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hk
    dsimp only [Cpack]
    nlinarith only [hp, hCmarker, hCouter, mul_nonneg hC.le
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) d)]
  let H : ℝ → ℝ := fun A => (5 : ℝ) ^ d *
    ((80000 : ℝ) ^ d * (1 + (1 + 10 * (A + 1) ^ 2) ^ d) *
      (1 + 4 * (33 / 64 : ℝ) / r₀) ^ d * (2 * (3200 : ℝ) ^ d))
  let Λloc := (20 : ℝ) ^ ((d : ℝ) - 2) * (4 : ℝ) ^ (2 - (d : ℝ)) * Λ
  let ρlow := min (1 / 32 : ℝ) ((b / 2) / (8 * (Λloc + 1)))
  let CB := (2 : ℝ) ^ d * H 400
  let CE := H (50 / ρlow) + C_local * H 400
  let Ccontent := C + (5 : ℝ) ^ d + |CB| + |CE| + 1
  have hcontent : 0 < Ccontent := by dsimp only [Ccontent]; positivity
  have hCB : CB ≤ Ccontent := by
    have hpow := pow_nonneg (by norm_num : (0 : ℝ) ≤ 5) d
    have habs := le_abs_self CB
    have hother := abs_nonneg CE
    dsimp only [Ccontent]
    linarith only [hC, hpow, habs, hother]
  have hCE : CE ≤ Ccontent := by
    have hpow := pow_nonneg (by norm_num : (0 : ℝ) ≤ 5) d
    have habs := le_abs_self CE
    have hother := abs_nonneg CB
    dsimp only [Ccontent]
    linarith only [hC, hpow, habs, hother]
  have hCC : C ≤ Ccontent := by
    have hp := pow_nonneg (by norm_num : (0 : ℝ) ≤ 5) d
    have hCB0 := abs_nonneg CB
    have hCE0 := abs_nonneg CE
    dsimp only [Ccontent]
    linarith only [hp, hCB0, hCE0]
  have hfive : (5 : ℝ) ^ d ≤ Ccontent := by
    have hCB0 := abs_nonneg CB
    have hCE0 := abs_nonneg CE
    dsimp only [Ccontent]
    linarith only [hC, hCB0, hCE0]
  have hH (A : ℝ) : 0 ≤ H A := by dsimp only [H, r₀]; positivity
  refine ⟨ξ, hξ, Cpack, hCpack, Ccontent, hcontent, σ, hσ, hσcap, ?_⟩
  intro n o u hu hstat henergy k hkd
  dsimp only
  have hemptyCover : ∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
      (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
      (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
        (∅ \ ⋃ j, range (f j)) = 0 := by
    exact ⟨fun _ _ => 0, fun _ => ⟨0, LipschitzWith.const 0⟩, by simp⟩
  rcases hcases n u o hu hstat henergy k hkd with hdrop | hhigh | hgram
  · obtain ⟨r, hr, hrcap, E, Fset, hdisj, hcenters, hcover, hsource,
      hgap, hEcontent, hFcontent, hpacking⟩ := hdrop
    refine ⟨∅, ∅, ∅, PEmpty, ↥E, ↥Fset, inferInstance, inferInstance, inferInstance,
      PEmpty.elim, PEmpty.elim, Subtype.val, fun _ => r,
      Subtype.val, fun _ => r, empty_subset _, empty_subset _, hemptyCover,
      empty_subset _, empty_subset _, hemptyCover,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; exact hx.elim
    · intro i; exact i.elim
    · intro i
      have hi1 : i.1 ∈ ball o 1 := hcenters (Finset.mem_union_left _ i.2)
      refine ⟨ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) hi1, hr,
        by linarith only [hrcap], ?_, hsource i.1 (Finset.mem_union_left _ i.2),
        hgap i.1 i.2⟩
      have hi : dist i.1 o < 1 := hi1
      linarith only [hi, hrcap]
    · intro i
      exact ⟨ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2)
        (hcenters (Finset.mem_union_right _ i.2)), hr, hrcap,
        hsource i.1 (Finset.mem_union_right _ i.2)⟩
    · have hc := ENNReal.ofReal_lt_ofReal_iff_of_nonneg
        (Finset.sum_nonneg (fun _ _ => pow_nonneg hr.le k)) |>.mpr hFcontent
      simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast, ENNReal.ofReal_pow hr.le] using hc
    · simp only [tsum_empty]; exact bot_le
    · have hc := ENNReal.ofReal_le_ofReal hEcontent
      have hsum : (∑' i : ↥E, ENNReal.ofReal r ^ k) ≤ ENNReal.ofReal C := by
        simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ,
          Fintype.card_coe, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast, ENNReal.ofReal_pow hr.le] using hc
      exact hsum.trans (ENNReal.ofReal_le_ofReal hCC)
    · intro x hx
      obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (hcover hx)
      rcases Finset.mem_union.mp hz with hzE | hzF
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨z, hzE⟩, hxz⟩))
      · exact Or.inr (mem_iUnion.mpr ⟨⟨z, hzF⟩, hxz⟩)
    · intro I x s hdisjoint hwindow hmeet
      have hm : ∀ i, (ball (x i) (s i / 2) ∩
          (↑(E ∪ Fset) : Set (EuclideanSpace ℝ (Fin d)))).Nonempty := by
        intro i
        obtain ⟨z, hzi, hz⟩ := hmeet i
        rcases hz with hz | hz
        · exact hz.elim
        refine ⟨z, hzi, ?_⟩
        rcases hz with ((hz | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
        · exact hz.elim
        · exact j.elim
        · exact Finset.mem_union_left _ j.2
        · exact Finset.mem_union_right _ j.2
      exact (hpacking x s (R := 4) (by norm_num) hdisjoint hm hwindow).trans (by
        rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 4),
          ← ENNReal.ofReal_mul hC.le]
        exact ENNReal.ofReal_le_ofReal (hfirst k hkd.le))
  · obtain ⟨a, ha, hcover, hsym, hcontent⟩ := hhigh
    have hsymε : IsQuantitativelySymmetric hu (k + 1) ε a 10 := by
      convert hsym using 1
      exact htol.symm
    refine ⟨∅, ∅, ∅, Unit, PEmpty, PEmpty, inferInstance, inferInstance, inferInstance,
      fun _ => a, fun _ => 5, PEmpty.elim, PEmpty.elim, PEmpty.elim, PEmpty.elim,
      empty_subset _, empty_subset _, hemptyCover,
      empty_subset _, empty_subset _, hemptyCover, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; exact hx.elim
    · intro i
      exact ⟨ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) ha,
        by norm_num, le_rfl, by simpa only [show (2 : ℝ) * 5 = 10 by norm_num] using hsymε⟩
    · intro i; exact i.elim
    · intro i; exact i.elim
    · simpa only [tsum_empty] using ENNReal.ofReal_pos.mpr hν
    · simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_unit, one_smul, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 5)] using
        ENNReal.ofReal_le_ofReal (hcontent.trans hfive)
    · simp only [tsum_empty]; exact bot_le
    · intro x hx
      exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨(), hcover hx⟩)))
    · intro I x s hdisjoint hwindow hmeet
      have hm : ∀ i, (ball (x i) (s i / 2) ∩ ({a} : Set _)).Nonempty := by
        intro i
        obtain ⟨z, hz, hzM⟩ := hmeet i
        rcases hzM with hzM | hzM
        · exact hzM.elim
        refine ⟨z, hz, ?_⟩
        rcases hzM with ((he | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
        · exact he.elim
        · exact mem_singleton a
        · exact j.elim
        · exact j.elim
      have hh := Metric.tsum_pow_le_card_mul_of_disjoint_ball_meets_finset
        ({a} : Finset _) x s o (R := 4) (by norm_num) hdisjoint
        (by simpa only [Finset.coe_singleton] using hm) hwindow k
      simp only [Finset.card_singleton, Nat.cast_one, one_mul] at hh
      exact hh.trans (by
        rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 4)]
        exact ENNReal.ofReal_le_ofReal (hsingle k hkd.le))
  · obtain ⟨a, P₀, ha, hP₀, hupper, hnear, hscore, hhigh,
      L, hF, D, hfullCover, halpha, hplane, hassigned, hlocalize,
      hdata, hgeometry, hraw, hterminal⟩ := hgram
    let hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
    let ε₀ := (2 : ℝ) ^ (d + 1) * (F * εann)
    let M := sSup ((fun z => regularizedDirichletEnergy hu z 16) '' ball o 1)
    let cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
      (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
        k g ε₀ M) (P₀ : Set (EuclideanSpace ℝ (Fin d)))
    let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
    let T := K ∩ ball o 2
    let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
    let Uraw := ⋃ y ∈ K ∩ ball o 2,
      closedBall y (min (c y) (2 * (1 / (10 : ℝ) ^ 16)) / 100)
    let A := (ball o 2 \ Uraw) ∩ ball o 1
    let Z := K ∩ ball o 1 ∩ {x | c x = 0}
    let Tplus := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
      dist y x ≤ min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100}
    obtain ⟨hfinite, hDini, hcoverN, hcoverP, hupperK, hupperFinite,
      hsmall, hreg, h8, hback, hfine, hcert⟩ := hdata
    have hregNN : _ ≤ (1 / 100000 : ℝ≥0) := NNReal.coe_le_coe.mp
      (hreg.trans (min_le_left (1 / 100000 : ℝ) (1 / 200)))
    have hcoarse : ∀ t : ℝ, 1 ≤ t → t < 2 →
        (L ((2 : ℝ) • (0 : EuclideanSpace ℝ (Fin d))) (2 * t)).map
          (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) =
            P₀.toAffineSubspace := by
      intro t ht _ht2
      rw [smul_zero, hback 0 (2 * t) (by linarith only [ht])]
      exact P₀.toAffineSubspace_map_homothety_zero (by norm_num)
    obtain ⟨pseed, _hpseed, hpT, _hdist, _hnearT⟩ :=
      D.exists_zero_seed_fourfold_limit_point_in_original_two_ball
        hF hsmall P₀ hcoarse o a ha
    have hTnonempty : T.Nonempty := ⟨_, hpT⟩
    obtain ⟨hrawU, hrawA, hrawEq, hunit⟩ := hraw
    obtain ⟨w, s, J, hs, hJ, hTcover, B, E, Fset, hmark, hcountQ, hcountLabels,
      hoffset, hparents, hBcontent, hEcontent, hFcontent, hpacking⟩ := hterminal
    let P := Σ i : Fin Ncolor, {y // y ∈ J i}
    let : ∀ i : Fin Ncolor, Countable {y // y ∈ J i} :=
      fun i => (hJ i).2.1.to_subtype
    let Low := {p : P | s p.2.1 = (c (w p.2.1) / 50) *
        min (1 / 32 : ℝ)
          ((b / 2) / (8 * ((20 : ℝ) ^ ((d : ℝ) - 2) *
            (4 : ℝ) ^ (2 - (d : ℝ)) * Λ + 1))) ∧
      ball p.2.1 (20 * s p.2.1) ⊆ ball o 20 ∧
      sSup ((fun z => regularizedDirichletEnergy hu z (16 * s p.2.1)) ''
        ball p.2.1 (s p.2.1)) < M - b / 2}
    let re := fun p : P => if p ∈ Low then s p.2.1 else s p.2.1 * α
    let IB := Σ p : P, {z // z ∈ B p}
    let IE := Σ p : P, {z // z ∈ E p}
    let IF := Σ p : P, {z // z ∈ Fset p}
    have hparent (p : P) : p.2.1 ∈ Tplus := (hJ p.1).1 p.2.2
    have hsp (p : P) : 0 < s p.2.1 ∧ s p.2.1 ≤ 1 / 2 :=
      ⟨(hs p.2.1 (hparent p)).2.2.2.2.1, (hs p.2.1 (hparent p)).2.2.2.2.2.1⟩
    have hren (p : P) : 0 < re p ∧ re p ≤ s p.2.1 := by
      dsimp only [re]
      split_ifs
      · exact ⟨(hsp p).1, le_rfl⟩
      · exact ⟨mul_pos (hsp p).1 hα,
          mul_le_of_le_one_right (hsp p).1.le (by linarith only [hαcap])⟩
    have hcenter (p : P) {z : EuclideanSpace ℝ (Fin d)}
        (hz : z ∈ B p ∪ (E p ∪ Fset p)) :
        dist z o < s p.2.1 + 1 := by
      have hzP : dist z p.2.1 < s p.2.1 := (hmark p).1 hz
      have hpO : dist p.2.1 o < 1 := (hparent p).1
      exact (dist_triangle z p.2.1 o).trans_lt (add_lt_add hzP hpO)
    obtain ⟨f, hf, hfnull⟩ := hcoverP
    have hZcover : (Measure.sphericalHausdorffMeasure k :
        Measure (EuclideanSpace ℝ (Fin d))) (Z \ ⋃ j, range (f j)) = 0 := by
      apply le_antisymm _ bot_le
      calc
        _ ≤ (Measure.sphericalHausdorffMeasure k :
              Measure (EuclideanSpace ℝ (Fin d)))
            ((K ∩ ball o 1) \ ⋃ j, range (f j)) :=
          measure_mono (fun z hz => ⟨hz.1.1, hz.2⟩)
        _ = 0 := hfnull
    have hε₀ : ε₀ ≤ ε := by
      have hFone : 1 ≤ F := by
        have hp : 0 ≤ (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d := by positivity
        dsimp only [F]
        linarith only [hp]
      have hε₀pos : 0 ≤ ε₀ := by dsimp only [ε₀]; positivity
      have ht : 3 * F * ε₀ = ε := by simpa only [ε₀, mul_assoc] using htol
      nlinarith only [hFone, hε₀pos, ht]
    refine ⟨T, A, Z, IB, IE, IF, inferInstance, inferInstance, inferInstance,
      fun i => i.2.1, fun i => 2 * s i.1.2.1,
      fun i => i.2.1, fun i => re i.1,
      fun i => i.2.1, fun i => s i.1.2.1 * α,
      inter_subset_right,
      (fun z hz => ⟨hz.1.1, ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) hz.1.2⟩),
      hfullCover, inter_subset_right, fun _ hz => hz.1.2, ⟨f, hf, hZcover⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨t, ht, htlower, htcap, htSource, hsym, hnot⟩ :=
        hlocalize x hx.2 hx.1.2
      exact ⟨hTnonempty, t, ht, htlower, htcap, hsym⟩
    · intro i
      have hc := hcenter i.1 (Finset.mem_union_left _ i.2.2)
      have hball := (hmark i.1).2.2.2.2.2.1 i.2.1 i.2.2
      exact ⟨by change dist i.2.1 o < 2; linarith only [hc, (hsp i.1).2],
        mul_pos (by norm_num) (hsp i.1).1,
        by linarith only [(hsp i.1).2], innerStep_symmetry_mono hball.1 hε₀⟩
    · intro i
      have hc := hcenter i.1
        (Finset.mem_union_right _ (Finset.mem_union_left _ i.2.2))
      have hgap := (hmark i.1).2.2.2.2.2.2.1 i.2.1 i.2.2
      have hgap' : sSup ((fun z => regularizedDirichletEnergy hu z (16 * re i.1)) ''
          ball i.2.1 (re i.1)) < M - ξ := by
        by_cases hl : i.1 ∈ Low
        · simp only [re, ite_eq_left hl]
          simp only [Low, c, cv, hw, ε₀, F, M, mem_ofPred_eq] at hl
          simpa only [c, cv, hw, ε₀, F, M, mem_ofPred_eq, ite_eq_left hl] using hgap.2
        · simp only [re, ite_eq_right hl]
          simp only [Low, c, cv, hw, ε₀, F, M, mem_ofPred_eq] at hl
          simpa only [c, cv, hw, ε₀, F, M, mem_ofPred_eq, ite_eq_right hl] using hgap.2
      refine ⟨?_, (hren i.1).1, (hren i.1).2.trans (hsp i.1).2,
        ?_, ?_, hgap'⟩
      · change dist i.2.1 o < 2
        linarith only [hc, (hsp i.1).2]
      · linarith only [hc, (hren i.1).2, (hsp i.1).2]
      · apply Metric.ball_subset_ball'
        linarith only [hc, (hren i.1).2, (hsp i.1).2]
    · intro i
      have hc := hcenter i.1
        (Finset.mem_union_right _ (Finset.mem_union_right _ i.2.2))
      refine ⟨?_, mul_pos (hsp i.1).1 hα, ?_,
        (hmark i.1).2.2.2.2.2.2.2 i.2.1 i.2.2⟩
      · change dist i.2.1 o < 2
        linarith only [hc, (hsp i.1).2]
      · nlinarith only [mul_le_mul (hsp i.1).2 hαcap hα.le (by norm_num)]
    · change (∑' i : Σ p : P, {z // z ∈ Fset p},
          ENNReal.ofReal (s i.1.2.1 * α) ^ k) < ENNReal.ofReal ν
      rw [ENNReal.tsum_sigma']
      simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe] using hFcontent
    · change (∑' i : Σ p : P, {z // z ∈ B p},
          ENNReal.ofReal (2 * s i.1.2.1) ^ k) ≤ ENNReal.ofReal Ccontent
      rw [ENNReal.tsum_sigma']
      simp_rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe]
      have hc := hBcontent
      simp only [Finset.sum_const] at hc
      apply hc.trans
      change (2 : ℝ≥0∞) ^ d * ENNReal.ofReal (H 400) ≤ ENNReal.ofReal Ccontent
      rw [← show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num,
        ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_mul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d)]
      exact ENNReal.ofReal_le_ofReal hCB
    · change (∑' i : Σ p : P, {z // z ∈ E p},
          ENNReal.ofReal (re i.1) ^ k) ≤ ENNReal.ofReal Ccontent
      rw [ENNReal.tsum_sigma']
      simp_rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe]
      have hc : (∑' p : P, ∑ _z ∈ E p, ENNReal.ofReal (re p) ^ k) ≤
          ENNReal.ofReal (H (50 / ρlow)) +
            ENNReal.ofReal C_local * ENNReal.ofReal (H 400) := by
        convert hEcontent using 1
        congr 1
        funext p
        apply Finset.sum_congr rfl
        intro z hz
        by_cases hl : p ∈ Low
        · simp only [re, ite_eq_left hl]
          simp only [Low, c, cv, hw, ε₀, F, M, mem_ofPred_eq] at hl
          simp only [mem_ofPred_eq, ite_eq_left hl]
        · simp only [re, ite_eq_right hl]
          simp only [Low, c, cv, hw, ε₀, F, M, mem_ofPred_eq] at hl
          simp only [mem_ofPred_eq, ite_eq_right hl]
      simp only [Finset.sum_const] at hc
      apply hc.trans
      rw [← ENNReal.ofReal_mul hC_local.le,
        ← ENNReal.ofReal_add (hH _) (mul_nonneg hC_local.le (hH _))]
      exact ENNReal.ofReal_le_ofReal hCE
    · intro x hx
      rcases hunit hx with (hxA | hxZ) | hxT
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hxA, hx⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hxZ)))
      · obtain ⟨i, hi⟩ := mem_iUnion.mp (hTcover hxT)
        obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hi
        let p : P := ⟨i, ⟨y, hy⟩⟩
        have hxy' : x ∈ ball y (s y) :=
          ball_subset_ball (by have hp := (hsp p).1; linarith only [hp]) hxy
        rcases (hmark p).2.2.2.2.1 hxy' with (hxB | hxE) | hxF
        · obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp hxB
          exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨p, ⟨z, hz⟩⟩, hxz⟩)))
        · obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp hxE
          have hxe : x ∈ ball z (re p) := by
            by_cases hl : p ∈ Low
            · simp only [re, ite_eq_left hl]
              simp only [Low, c, cv, hw, ε₀, F, M, mem_ofPred_eq] at hl
              simpa only [c, cv, hw, ε₀, F, M, mem_ofPred_eq, ite_eq_left hl] using hxz
            · simp only [re, ite_eq_right hl]
              simp only [Low, c, cv, hw, ε₀, F, M, mem_ofPred_eq] at hl
              simpa only [c, cv, hw, ε₀, F, M, mem_ofPred_eq, ite_eq_right hl] using hxz
          exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨p, ⟨z, hz⟩⟩, hxe⟩))
        · obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp hxF
          exact Or.inr (mem_iUnion.mpr ⟨⟨p, ⟨z, hz⟩⟩, hxz⟩)
    · intro I x t hdisjoint hwindow hmeet
      have hmarkers {J : Type} (x : J → EuclideanSpace ℝ (Fin d)) (t : J → ℝ)
          (hdisjoint : Pairwise (fun i j => Disjoint (ball (x i) (t i)) (ball (x j) (t j))))
          (hwindow : ∀ i, ball (x i) (t i) ⊆ ball o 4)
          (hmeet : ∀ i, (ball (x i) (t i / 2) ∩
            (Z ∪ range (fun i : IB => i.2.1) ∪ range (fun i : IE => i.2.1) ∪
              range (fun i : IF => i.2.1))).Nonempty) :
          (∑' i, ENNReal.ofReal (t i) ^ k) ≤ ENNReal.ofReal Cmarker := by
        have hm : ∀ i, (ball (x i) (t i / 2) ∩
            ((K ∩ ball o 2 ∩
              {z | min (c z) (2 * (1 / (10 : ℝ) ^ 16)) / 100 = 0}) ∪
                ⋃ p : P, ((B p ∪ (E p ∪ Fset p) : Finset _) :
                  Set (EuclideanSpace ℝ (Fin d))))).Nonempty := by
          intro i
          obtain ⟨z, hzi, hz⟩ := hmeet i
          refine ⟨z, hzi, ?_⟩
          rcases hz with ((hzZ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
          · exact Or.inl ⟨⟨hzZ.1.1,
              ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) hzZ.1.2⟩,
              by
                change min (c z) (2 * (1 / (10 : ℝ) ^ 16)) / 100 = 0
                rw [hzZ.2, min_eq_left
                  (by positivity : (0 : ℝ) ≤ 2 * (1 / (10 : ℝ) ^ 16)), zero_div]⟩
          · exact Or.inr (mem_iUnion.mpr ⟨j.1, Finset.mem_union_left _ j.2.2⟩)
          · exact Or.inr (mem_iUnion.mpr ⟨j.1,
              Finset.mem_union_right _ (Finset.mem_union_left _ j.2.2)⟩)
          · exact Or.inr (mem_iUnion.mpr ⟨j.1,
              Finset.mem_union_right _ (Finset.mem_union_right _ j.2.2)⟩)
        exact hpacking x t hdisjoint hwindow hm
      let Ctest : Set I := {i | (ball (x i) (t i / 2) ∩ T).Nonempty}
      have hcarrier :=
        D.tsum_pow_le_dimensional_of_disjoint_balls_half_meet_fourfold_limitMap_in_original_two_ball
          hF hregNN hupperK o a ha (fun i : Ctest => x i) (fun i => t i)
          (fun i j hij => hdisjoint (fun he => hij (Subtype.ext he)))
          (fun i => i.property) (fun i => hwindow i)
      have hcarrier' : (∑' i : Ctest, ENNReal.ofReal (t i) ^ k) ≤
          ENNReal.ofReal Couter := by
        simpa only [Couter, r₀, finrank_euclideanSpace_fin,
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_ofNat] using hcarrier
      have hmarkers' := hmarkers (fun i : ↥(Ctestᶜ) => x i) (fun i => t i)
        (fun i j hij => hdisjoint (fun he => hij (Subtype.ext he)))
        (fun i => hwindow i) (by
          intro i
          obtain ⟨z, hz, hzT | hzM⟩ := hmeet i
          · exact (i.property ⟨z, hz, hzT⟩).elim
          · exact ⟨z, hz, hzM⟩)
      have hsplit : (∑' i : Ctest, ENNReal.ofReal (t i) ^ k) +
          (∑' i : ↥(Ctestᶜ), ENNReal.ofReal (t i) ^ k) =
            ∑' i, ENNReal.ofReal (t i) ^ k :=
        ENNReal.summable.tsum_add_tsum_compl
          (f := fun i => ENNReal.ofReal (t i) ^ k) ENNReal.summable
      rw [← hsplit]
      refine (add_le_add hcarrier' hmarkers').trans ?_
      rw [← ENNReal.ofReal_add hCouter.le hCmarker.le]
      apply ENNReal.ofReal_le_ofReal
      have hp : 0 ≤ (C + 1) * (4 : ℝ) ^ d := by positivity
      dsimp only [Cpack]
      linarith only [hp]

/-- The previous content API is the restriction of the same full-carrier step. -/
theorem exists_actual_inner_refinement_step_with_content
    (d : ℕ) (hd : 0 < d) {Λ ε ν : ℝ}
    (hΛ : 0 ≤ Λ) (hε : 0 < ε) (hν : 0 < ν) :
    ∃ ξ > (0 : ℝ), ∃ Cpack > (0 : ℝ), ∃ Ccontent > (0 : ℝ),
      ∀ {n : ℕ} (o : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)),
      IsDomainStationary hu →
      (∫ z in ball o 20, weakEnergyDensity hu z) ≤ Λ →
      ∀ k : ℕ, k < d →
      let M := sSup ((fun z => regularizedDirichletEnergy hu z 16) '' ball o 1)
      ∃ (A Z : Set (EuclideanSpace ℝ (Fin d))) (IB IE IF : Type),
        Countable IB ∧ Countable IE ∧ Countable IF ∧
        ∃ (xb : IB → EuclideanSpace ℝ (Fin d)) (rb : IB → ℝ)
          (xe : IE → EuclideanSpace ℝ (Fin d)) (re : IE → ℝ)
          (xf : IF → EuclideanSpace ℝ (Fin d)) (rf : IF → ℝ),
          A ⊆ ball o 1 ∧ Z ⊆ ball o 1 ∧
          (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
            (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
            (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
              (Z \ ⋃ j, range (f j)) = 0) ∧
          (∀ x ∈ A, ∃ s : ℝ, 0 < s ∧ s ≤ 1 / 2 ∧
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
          ∀ {I : Type} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ),
            Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
            (∀ i, ball (x i) (s i) ⊆ ball o 4) →
            (∀ i, (ball (x i) (s i / 2) ∩
              (Z ∪ range xb ∪ range xe ∪ range xf)).Nonempty) →
            ∑' i, ENNReal.ofReal (s i) ^ k ≤ ENNReal.ofReal Cpack := by
  obtain ⟨ξ, hξ, Cpack, hCpack, Ccontent, hCcontent, σ, hσ, hσcap, hstep⟩ :=
    exists_actual_inner_refinement_step_with_full_carrier d hd hΛ hε hν
  refine ⟨ξ, hξ, Cpack, hCpack, Ccontent, hCcontent, ?_⟩
  intro n o u hu hstat henergy k hkd
  obtain ⟨T, A, Z, IB, IE, IF, hIB, hIE, hIF, xb, rb, xe, re, xf, rf,
    hT, hZT, hTrect, hA, hZ, hrect, hsymA, hB, hE, hF,
    hFcontent, hBcontent, hEcontent, hcover, hpacking⟩ :=
      hstep o hu hstat henergy k hkd
  refine ⟨A, Z, IB, IE, IF, hIB, hIE, hIF, xb, rb, xe, re, xf, rf,
    hA, hZ, hrect, ?_, hB, hE, hF, hFcontent, hBcontent, hEcontent, hcover, ?_⟩
  · intro x hx
    obtain ⟨_hTne, s, hs, _hlower, hcap, hsym⟩ := hsymA x hx
    exact ⟨s, hs, hcap, hsym⟩
  · intro I x s hdisjoint hwindow hmeet
    apply hpacking x s hdisjoint hwindow
    intro i
    obtain ⟨z, hz, hzM⟩ := hmeet i
    exact ⟨z, hz, Or.inr hzM⟩

/-- Forgetting terminal content retains the original local-step contract. -/
theorem exists_actual_inner_refinement_step
    (d : ℕ) (hd : 0 < d) {Λ ε ν : ℝ}
    (hΛ : 0 ≤ Λ) (hε : 0 < ε) (hν : 0 < ν) :
    ∃ ξ > (0 : ℝ), ∃ Cpack > (0 : ℝ),
      ∀ {n : ℕ} (o : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)),
      IsDomainStationary hu →
      (∫ z in ball o 20, weakEnergyDensity hu z) ≤ Λ →
      ∀ k : ℕ, k < d →
      let M := sSup ((fun z => regularizedDirichletEnergy hu z 16) '' ball o 1)
      ∃ (A Z : Set (EuclideanSpace ℝ (Fin d))) (IB IE IF : Type),
        Countable IB ∧ Countable IE ∧ Countable IF ∧
        ∃ (xb : IB → EuclideanSpace ℝ (Fin d)) (rb : IB → ℝ)
          (xe : IE → EuclideanSpace ℝ (Fin d)) (re : IE → ℝ)
          (xf : IF → EuclideanSpace ℝ (Fin d)) (rf : IF → ℝ),
          A ⊆ ball o 1 ∧ Z ⊆ ball o 1 ∧
          (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
            (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
            (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
              (Z \ ⋃ j, range (f j)) = 0) ∧
          (∀ x ∈ A, ∃ s : ℝ, 0 < s ∧ s ≤ 1 / 2 ∧
            IsQuantitativelySymmetric hu (k + 1) ε x s) ∧
          (∀ i, xb i ∈ ball o 2 ∧ 0 < rb i ∧
            IsQuantitativelySymmetric hu (k + 1) ε (xb i) (2 * rb i)) ∧
          (∀ i, xe i ∈ ball o 2 ∧ 0 < re i ∧ re i ≤ 1 / 2 ∧
            dist (xe i) o + 17 * re i ≤ 20 ∧
            ball (xe i) (20 * re i) ⊆ ball o 20 ∧
            sSup ((fun z => regularizedDirichletEnergy hu z (16 * re i)) ''
              ball (xe i) (re i)) < M - ξ) ∧
          (∀ i, xf i ∈ ball o 2 ∧ 0 < rf i ∧ rf i ≤ 1 / 32 ∧
            ball (xf i) (20 * rf i) ⊆ ball o 20) ∧
          (∑' i, ENNReal.ofReal (rf i) ^ k) < ENNReal.ofReal ν ∧
          ball o 1 ⊆ A ∪ Z ∪ (⋃ i, ball (xb i) (rb i)) ∪
            (⋃ i, ball (xe i) (re i)) ∪ ⋃ i, ball (xf i) (rf i) ∧
          ∀ {I : Type} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ),
            Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
            (∀ i, ball (x i) (s i) ⊆ ball o 4) →
            (∀ i, (ball (x i) (s i / 2) ∩
              (Z ∪ range xb ∪ range xe ∪ range xf)).Nonempty) →
            ∑' i, ENNReal.ofReal (s i) ^ k ≤ ENNReal.ofReal Cpack := by
  obtain ⟨ξ, hξ, Cpack, hCpack, Ccontent, hCcontent, hstep⟩ :=
    exists_actual_inner_refinement_step_with_content d hd hΛ hε hν
  refine ⟨ξ, hξ, Cpack, hCpack, ?_⟩
  intro n o u hu hstat henergy k hkd
  obtain ⟨A, Z, IB, IE, IF, hIB, hIE, hIF, xb, rb, xe, re, xf, rf,
    hA, hZ, hrect, hsymA, hB, hE, hF, hFcontent, hBcontent, hEcontent,
    hcover, hpacking⟩ := hstep o hu hstat henergy k hkd
  exact ⟨A, Z, IB, IE, IF, hIB, hIE, hIF, xb, rb, xe, re, xf, rf,
    hA, hZ, hrect, hsymA,
    fun i => ⟨(hB i).1, (hB i).2.1, (hB i).2.2.2⟩,
    hE, hF, hFcontent, hcover, hpacking⟩

end DeGiorgi
end

end
