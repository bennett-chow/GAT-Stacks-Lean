/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1528NullSliceAEPiece

/-! # Theorem 15.28(b) for almost every time at `Δ = 1, 2`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.28(b) (l.4996), the
almost-every-time statement, used at `Δ = 1` in the proof of Proposition 16.1 (l.5894).

* `thm1528NullSliceAEOne`: `Thm1528NullSliceAEStatement E n 1`. A radius `rad'` of a
  subsequence of the truncated rows (`thm1528RadiusSelection` on `truncRows`) vanishes wherever
  `rad` does (`truncRows_radius_zero`); for `t ∈ (a, 0)` the pieces `P*(x_∞; A, -T_i)` with
  `t ∈ [-T_i, -1/(j+1)]` exhaust `𝒳_t` (finite `W₁` distances), and each has almost every slice
  null (`thm1528NullSliceAE_piece`). The good set is the countable intersection over `(i, j, A)`.
* `thm1528NullSliceAE_two_of_one`: the conclusion does not depend on `Δ`, so level `2` follows
  from level `1` with the working assumption at `Δ = 1` discharged
  (`canonicalSplittingRegularity_one`).
* `thm1528NullSliceAETwo`: `Thm1528NullSliceAEStatement E n 2`.

No `Thm1528CoverStatement`, radius transfer, `ℛ ⊆ ℛ*`, Proposition 16.1 or Corollary 16.2 is
used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open MeasureTheory.ProbabilityMeasure
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped ENNReal NNReal Topology

universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Theorem 15.28(b), almost every time, `Δ = 1`** (l.4996): `𝒮*_t` has measure zero for
almost every window time. -/
theorem thm1528NullSliceAEOne {n : ℕ} : Thm1528NullSliceAEStatement.{u} E n 1 := by
  intro _ hn _ _ Y Z hlim φ R C hZ a M hlt hS rad hrad
  classical
  have hZt : IsLimitRowSlabLimit (truncRows Z) φ R C := hZ
  obtain ⟨ψ, hψ, rad', hrad'⟩ := thm1528RadiusSelection Y (truncRows Z) hlim φ R C hZt
  rcases le_or_gt 0 a with ha | ha
  · exact ⟨univ, MeasurableSet.univ, by simp, fun t ht _ =>
      (by linarith [ht.1, ht.2] : False).elim⟩
  have hmem : ∀ x : ℝ, x ≤ 0 → x ∈ R.times := fun x hx => (Set.ext_iff.mp hZ.2.1 x).2 hx
  have hconc : R.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) :=
    (hZ.2.2.2.1 (Iic 0) subset_rfl).concentrated
  obtain ⟨x0⟩ := nonempty_of_isProbabilityMeasure
    (R.conjugate.probability ⟨0, hmem 0 le_rfl⟩ : Measure (R.flow.Slice ⟨0, hmem 0 le_rfl⟩))
  let x₀ : R.flow.SpaceTime := ⟨⟨0, hmem 0 le_rfl⟩, x0⟩
  have hx₀ : (x₀.time : ℝ) = 0 := rfl
  let Tn : ℕ → ℝ≥0 := limitRowCoverTime a ha
  have hbase : ∀ i, (x₀.time : ℝ) - Tn i ∈ R.times := fun i =>
    hmem _ (by rw [hx₀]; linarith [limitRowCoverTime_pos a ha i])
  let vj : ℕ → ℝ := fun j => -(1 / ((j : ℝ) + 1))
  have hvj : ∀ j, vj j < 0 := fun j => neg_neg_of_pos Nat.one_div_pos_of_nat
  have hpiece : ∀ p : ℕ × ℕ × ℕ, ∃ G : Set ℝ, MeasurableSet G ∧ volume Gᶜ = 0 ∧
      ∀ s : R.times, (s : ℝ) ∈ Icc (-(Tn p.1 : ℝ)) (vj p.2.1) → (s : ℝ) ∈ G →
        (R.conjugate.probability s : Measure (R.flow.Slice s))
          {y | (⟨s, y⟩ : R.flow.SpaceTime) ∈
              R.flow.parabolicNeighborhood x₀ (p.2.2 : ℝ≥0) (Tn p.1) 0 (hbase p.1) ∧
            (⟨s, y⟩ : R.flow.SpaceTime) ∈ thm1528Star rad' a} = 0 := by
    rintro ⟨i, j, A⟩
    rcases le_or_gt (-(Tn i : ℝ)) (vj j) with huv | huv
    · exact thm1528NullSliceAE_piece hn hlim hZ hψ hrad' a x₀ hx₀ (Tn i)
        (limitRowCoverTime_lt a ha i) (hbase i) A huv (hvj j)
    · exact ⟨univ, MeasurableSet.univ, by simp, fun s hs _ =>
        absurd (hs.1.trans hs.2) (not_le.2 huv)⟩
  choose G hG hGc hGnull using hpiece
  refine ⟨⋂ p, G p, MeasurableSet.iInter hG, ?_, ?_⟩
  · rw [compl_iInter]
    exact measure_iUnion_null hGc
  intro t ht htG
  obtain ⟨i, hi⟩ := exists_limitRowCoverTime_le a ha ht.1
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (neg_pos.2 ht.2)
  have htj : (t : ℝ) ≤ vj j := by
    change (t : ℝ) ≤ -(1 / ((j : ℝ) + 1))
    linarith
  have hy : (⟨(x₀.time : ℝ) - Tn i, hbase i⟩ : R.times) ≤ t := by
    change (x₀.time : ℝ) - Tn i ≤ (t : ℝ)
    rw [hx₀]
    linarith
  have hnull : (R.conjugate.probability t : Measure (R.flow.Slice t))
      {x | (⟨t, x⟩ : R.flow.SpaceTime) ∈ thm1528Star rad a} = 0 := by
    refine measure_mono_null (t := ⋃ A : ℕ, {y | (⟨t, y⟩ : R.flow.SpaceTime) ∈
        R.flow.parabolicNeighborhood x₀ (A : ℝ≥0) (Tn i) 0 (hbase i) ∧
        (⟨t, y⟩ : R.flow.SpaceTime) ∈ thm1528Star rad' a}) ?_
      (measure_iUnion_null fun A => hGnull (i, j, A) t ⟨hi, htj⟩ (mem_iInter.1 htG _))
    intro x hx
    obtain ⟨-, h0⟩ := hx
    have h0' : rad' (⟨t, x⟩ : R.flow.SpaceTime) = 0 :=
      truncRows_radius_zero hlim hZ hψ hrad' hlt hS hrad ⟨t, x⟩ ht h0
    have hfin := kernelProbability_wassersteinOnePrimal_ne_top R.flow hconc
      ⟨(x₀.time : ℝ) - Tn i, hbase i⟩ x₀.time t (sub_le_self _ (Tn i).coe_nonneg) hy
      x₀.point x
    obtain ⟨A, hA⟩ := exists_nat_gt (wassersteinOnePrimal
      (R.flow.kernelProbability ⟨(x₀.time : ℝ) - Tn i, hbase i⟩ x₀.time
        (sub_le_self _ (Tn i).coe_nonneg) x₀.point)
      (R.flow.kernelProbability ⟨(x₀.time : ℝ) - Tn i, hbase i⟩ t hy x)).toReal
    have hlt' : wassersteinOnePrimal
        (R.flow.kernelProbability ⟨(x₀.time : ℝ) - Tn i, hbase i⟩ x₀.time
          (sub_le_self _ (Tn i).coe_nonneg) x₀.point)
        (R.flow.kernelProbability ⟨(x₀.time : ℝ) - Tn i, hbase i⟩ t hy x) < (A : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast]
      exact (ENNReal.lt_ofReal_iff_toReal_lt hfin).2 hA
    refine mem_iUnion.2 ⟨A, ⟨hy, ?_, ?_⟩, ht, h0'⟩
    · change (t : ℝ) ≤ (x₀.time : ℝ) + ((0 : ℝ≥0) : ℝ)
      rw [hx₀]
      simp only [NNReal.coe_zero, add_zero]
      exact ht.2.le
    · exact_mod_cast hlt'
  have hts : t < (⟨0, hmem 0 le_rfl⟩ : R.times) := by
    change (t : ℝ) < 0
    exact ht.2
  exact (ConjugateHeatFlow.measure_eq_zero_iff_isMeasureZeroSubset R.conjugate hts _).1 hnull

/-- **Level `2` from level `1`.** The conclusion of `Thm1528NullSliceAEStatement` does not depend
on `Δ`; the working assumption at `Δ = 1` holds (`canonicalSplittingRegularity_one`). -/
theorem thm1528NullSliceAE_two_of_one {n : ℕ} (h1 : Thm1528NullSliceAEStatement.{u} E n 1) :
    Thm1528NullSliceAEStatement.{u} E n 2 := by
  intro _ hn _ _
  exact h1 hn (canonicalSplittingRegularity_one n) le_rfl

/-- **Theorem 15.28(b), almost every time, `Δ = 2`** (l.4996): the `h1528` premise of the
general-`n` Proposition 17.3 frontier. -/
theorem thm1528NullSliceAETwo {n : ℕ} : Thm1528NullSliceAEStatement.{u} E n 2 :=
  thm1528NullSliceAE_two_of_one thm1528NullSliceAEOne

end RicciFlow.Bamler.Structure
