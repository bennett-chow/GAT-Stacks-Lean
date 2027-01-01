/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitPerLimitNull

/-! # The singular cover from the uniform subsequence cover of `𝒮*(κ)`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.28(a) (l.4988–4995, l.5016).
`NoncollapsedRFLimitSingularCoverStatement` (`BoxThm24b.lean`, `Δ = 3`) follows from
`NoncollapsedRFLimitSubseqStarCoverUnifStatement` (`NoncollapsedRFLimitPerLimitNull.lean`).

* `𝒮 ⊆ 𝒮*(κ)`: a point of `ℛ*(κ)` is regular (Lemma 9.23 chart export,
  `lemma923_chart_uniform_bounded`, applied to the subsequence setting).
* `singularSliceCoverAt_of_setSliceCoverAt`: a cover of a superset `B ⊇ 𝒮` gives a cover of `𝒮`
  with centres in `𝒮`. A centre `q ∈ B` whose `P*(q; r/2)` meets `𝒮 ∩ U_A` is replaced by a
  point `q'` of that intersection, and `P*(q; r/2) ⊆ P*(q'; r)`
  (`parabolicNeighborhood_subset_reverse_of_le`). The count is at most that at radius `r/2`,
  so the constant becomes `C₀ / 2^{-n+1-η}`; `η` and the pieces are unchanged, and `r₀` shrinks
  to `min r₀ √σ` so that the new base time `t(q') - r²` lies above `a`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped ENNReal NNReal

universe u
namespace RicciFlow.Bamler.Structure

/-- **A cover of a superset of `𝒮` gives the singular cover, recentred on `𝒮`.** -/
theorem singularSliceCoverAt_of_setSliceCoverAt {I : Set ℝ} (F : MetricFlow.{u} I)
    (hI : OrdConnected I) (B : Set F.SpaceTime) (hsub : F.singularPart ⊆ B) {n Δ : ℕ}
    (t : I) (h : SetSliceCoverAt F B n Δ t) : SingularSliceCoverAt F n Δ t := by
  classical
  obtain ⟨U, hUcov, hU⟩ := h
  refine ⟨U, fun x hx => hUcov x (hsub hx), fun A => ?_⟩
  obtain ⟨a, σ, r₀, C₀, η, ha, hσ, hr₀, hC₀, hη, hηΔ, hUt, hc⟩ := hU A
  set e : ℝ := -(n : ℝ) - 2 + (Δ : ℝ) - η with he
  refine ⟨a, σ, min r₀ (Real.sqrt σ), C₀ / 2 ^ e, η, ha, hσ,
    lt_min hr₀ (Real.sqrt_pos.2 hσ), by positivity, hη, hηΔ, hUt, fun r hr => ?_⟩
  have hr0 : (0 : ℝ) < r := hr.1
  have hrr₀ : (r : ℝ) ≤ r₀ := hr.2.trans (min_le_left _ _)
  have hrσ : (r : ℝ) ≤ Real.sqrt σ := hr.2.trans (min_le_right _ _)
  have hrσ2 : (r : ℝ) ^ 2 ≤ σ := by
    nlinarith [Real.sq_sqrt hσ.le, Real.sqrt_nonneg σ]
  have hhalf : ((r / 2 : ℝ≥0) : ℝ) = (r : ℝ) / 2 := by push_cast; ring
  have hr2 : ((r / 2 : ℝ≥0) : ℝ) ∈ Ioc (0 : ℝ) r₀ := by
    rw [hhalf]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨c, hcsub, hcard, hcov⟩ := hc (r / 2) hr2
  let good : F.SpaceTime → Prop := fun q => ∃ q' ∈ F.singularPart ∩ U A,
    ∃ hb : (q.time : ℝ) - ((r / 2) ^ 2 : ℝ≥0) ∈ I,
      q' ∈ F.parabolicNeighborhood q (r / 2) ((r / 2) ^ 2) ((r / 2) ^ 2) hb
  let f : F.SpaceTime → F.SpaceTime := fun q => if hq : good q then Classical.choose hq else q
  have hf : ∀ q (hq : good q), f q ∈ F.singularPart ∩ U A ∧
      ∃ hb : (q.time : ℝ) - ((r / 2) ^ 2 : ℝ≥0) ∈ I,
        f q ∈ F.parabolicNeighborhood q (r / 2) ((r / 2) ^ 2) ((r / 2) ^ 2) hb := by
    intro q hq
    simp only [f, hq, ↓reduceDIte]
    exact Classical.choose_spec hq
  refine ⟨(c.filter good).image f, ?_, ?_, ?_⟩
  · intro q' hq'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hq')
    exact (hf q (Finset.mem_filter.1 hq).2).1
  · have hpow : ((r / 2 : ℝ≥0) : ℝ) ^ e = (r : ℝ) ^ e / 2 ^ e := by
      rw [hhalf, Real.div_rpow hr0.le (by norm_num)]
    calc (((c.filter good).image f).card : ℝ) ≤ c.card := by
          exact_mod_cast Finset.card_image_le.trans (Finset.card_filter_le _ _)
      _ ≤ C₀ * ((r / 2 : ℝ≥0) : ℝ) ^ e := hcard
      _ = C₀ / 2 ^ e * (r : ℝ) ^ e := by rw [hpow]; ring
  · intro z hz hzs
    obtain ⟨q, hq, hb, hzq⟩ := hcov z hz (hsub hzs)
    have hgood : good q := ⟨z, ⟨hzs, hz⟩, hb, hzq⟩
    obtain ⟨⟨-, hq'U⟩, hb', hq'⟩ := hf q hgood
    have hlow : a ≤ ((f q).time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) := by
      have := hUt _ hq'U
      push_cast
      linarith
    have hbase : ((f q).time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I :=
      hI.out ha (f q).time.2 ⟨hlow, sub_le_self _ (r ^ 2).coe_nonneg⟩
    refine ⟨f q, Finset.mem_image_of_mem f (Finset.mem_filter.2 ⟨hq, hgood⟩), hbase, ?_⟩
    have hA : 2 * (r / 2) ≤ r := by
      rw [← NNReal.coe_le_coe]
      push_cast
      linarith
    have hT : (r / 2) ^ 2 + (r / 2) ^ 2 ≤ r ^ 2 := by
      rw [← NNReal.coe_le_coe]
      push_cast
      nlinarith
    exact F.parabolicNeighborhood_subset_reverse_of_le (f q) q (r / 2) ((r / 2) ^ 2)
      ((r / 2) ^ 2) r (r ^ 2) (r ^ 2) hA hT hT hb' hbase hq' hzq

/-- **`NoncollapsedRFLimitSingularCoverStatement` from the uniform subsequence cover.** Along
the subsequence `κ` of the cover, `𝒮 ⊆ 𝒮*(κ)` since `ℛ*(κ) ⊆ ℛ` (Lemma 9.23 chart export);
the cover of `𝒮*(κ)` is recentred on `𝒮` (`singularSliceCoverAt_of_setSliceCoverAt`). -/
theorem noncollapsedRFLimitSingularCover_of_subseqStarCoverUnif
    (hcov : NoncollapsedRFLimitSubseqStarCoverUnifStatement) :
    NoncollapsedRFLimitSingularCoverStatement := by
  intro n _ Y₀ τ₀ Tinf L t
  have hS := L.toSetting (empty_subset L.J)
  have hIn := L.pairs_nontrivial
  obtain ⟨κ, hκ, hcover⟩ := hcov L hS hIn
  refine singularSliceCoverAt_of_setSliceCoverAt L.flow L.ordConnected _ ?_ t (hcover t)
  intro z hz hzs
  exact hz (lemma923_chart_uniform_bounded (L.toSetting_subseq κ hκ (empty_subset _)) _ _ _ z
    hzs (limitTimes_exists_gt (L.limit.subset z.time.2))).1

end RicciFlow.Bamler.Structure
