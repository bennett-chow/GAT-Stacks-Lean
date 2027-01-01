/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1528NullSliceAEPiece

/-! # Theorem 15.28(b) at every time, `Δ ≥ 3`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.28(b) (l.4996, "for all
`t ∈ I_∞ ∖ {0}` (if `Δ ≥ 3`)"), proof l.5017: (a) combined with `Lem_nu_Pstar_bound`.

* `CanonicalSplittingRegularity.mono_delta_sliceEvery`: Assumption 15.6 is monotone in `Δ`
  (the alternatives at smaller `Δ'` ask for more split directions).
* `thm1528NullSliceEvery_piece`: for a radius `rad'` of a subsequence of the truncated rows
  (`truncRows`, which end at their poles), every slice `t ∈ [-T, 0)` of
  `𝒮*(rad') ∩ P*(x_∞; A, -T)` is `ν_{x_∞;t}`-null, for `3 ≤ Δ ≤ n + 2`. Proposition 15.26 at
  the pole on the window (`thm1528SublevelCoverPole`, `ε = (Δ - 2)/2`), the pole mass bound
  (`limitRowPoleParabolicMass`) and the every-time branch of
  `radius_zero_local_nullity_of_sublevel_covers` with the radius `rad'` itself
  (`ε < Δ - 2`); the sublevel cover already covers `{rad' = 0}`, so no recentring is needed.
* `thm1528NullSliceEvery`: `Thm1528NullSliceEveryStatement E n Δ`. Pass to
  `Δ' = min Δ (n + 2) ≥ 3` (`n ≥ 1`); `𝒮*(rad)_t ⊆ 𝒮*(rad')_t` (`truncRows_radius_zero`), and
  the pieces `P*(x_∞; A, -T)`, `-T = (a + t)/2`, `A ∈ ℕ`, exhaust `𝒳_t` (finite `W₁`
  distances); a null set of the conjugate heat flow has measure zero in the sense of
  Definition 3.19 (`measure_eq_zero_iff_isMeasureZeroSubset`).

No `Thm1528CoverStatement`, radius transfer, `ℛ ⊆ ℛ*`, star cover for all sequences, or
Proposition 16.1 / Corollary 16.2 is used.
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

/-- **Assumption 15.6 is monotone in `Δ`.** The alternatives at a smaller `Δ'` ask for more
split directions, so they imply those at `Δ` (`IsStronglySplit.mono_dimension`). -/
theorem CanonicalSplittingRegularity.mono_delta_sliceEvery {n Δ Δ' : ℕ}
    (h : CanonicalSplittingRegularity.{u} n Δ) (hΔ : Δ' ≤ Δ) :
    CanonicalSplittingRegularity.{u} n Δ' := by
  intro Y
  obtain ⟨ε, hε, hh⟩ := h Y
  refine ⟨ε, hε, ?_⟩
  intro M _ _ _ _ _ D S hi hreg hflow K hK p T r hr hwin hN halt
  refine hh M D S hi hreg hflow K hK p T r hr hwin hN ?_
  have hΔz : (Δ' : ℤ) ≤ Δ := by exact_mod_cast hΔ
  rcases halt with hs | ⟨hst, hs⟩
  · exact Or.inl (hs.mono_dimension (by linarith))
  · exact Or.inr ⟨hst, hs.mono_dimension (by linarith)⟩

/-- **One piece of Theorem 15.28(b), every time, `3 ≤ Δ ≤ n + 2`.** For a radius `rad'` of a
subsequence `φ ∘ ψ` of the truncated rows, every slice `t ∈ [-T, 0)` of
`𝒮*(rad') ∩ P*(x_∞; A, -T)` is `ν_{x_∞;t}`-null. -/
theorem thm1528NullSliceEvery_piece [NeZero (Module.finrank ℝ E)] {n Δ : ℕ}
    (hn : Module.finrank ℝ E = n) (hΔ : CanonicalSplittingRegularity.{u} n Δ)
    (hΔn : Δ ≤ n + 2) (h3 : 3 ≤ Δ) {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y}
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    {rad' : R.flow.SpaceTime → ℝ≥0∞}
    (hrad' : Thm1528IsFullRadius (truncRows Z) (φ ∘ ψ) R
      (thm1528SubseqCorrespondence (truncRows Z) φ R C ψ) rad')
    (a : ℝ) (x₀ : R.flow.SpaceTime) (hx₀ : (x₀.time : ℝ) = 0) (Tm : ℝ≥0)
    (haT : a < -(Tm : ℝ)) (hbase : (x₀.time : ℝ) - Tm ∈ R.times) (A : ℕ) (t : R.times)
    (htl : -(Tm : ℝ) ≤ t) (ht0 : (t : ℝ) < 0) :
    (R.conjugate.probability t : Measure (R.flow.Slice t))
      {y | (⟨t, y⟩ : R.flow.SpaceTime) ∈
          R.flow.parabolicNeighborhood x₀ (A : ℝ≥0) Tm 0 hbase ∧
        (⟨t, y⟩ : R.flow.SpaceTime) ∈ thm1528Star rad' a} = 0 := by
  classical
  have hZt : IsLimitRowSlabLimit (truncRows Z) φ R C := hZ
  have hZ' := isLimitRowSlabLimit_subseq hZt hψ
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict hlim hZ' a
  obtain ⟨hlt', hS'⟩ := hN N le_rfl
  have hmem : ∀ x : ℝ, x ≤ 0 → x ∈ R.times := fun x hx => (Set.ext_iff.mp hZ.2.1 x).2 hx
  have hI : OrdConnected R.times := by rw [hZ.2.1]; exact ordConnected_Iic
  have hΔ3 : (3 : ℝ) ≤ Δ := by exact_mod_cast h3
  let P : Set R.flow.SpaceTime := R.flow.parabolicNeighborhood x₀ (A : ℝ≥0) Tm 0 hbase
  let U : Set R.flow.SpaceTime := P ∩ {z | (z.time : ℝ) < 0}
  have hPt : ∀ z ∈ P, -(Tm : ℝ) ≤ (z.time : ℝ) := by
    intro z hz
    obtain ⟨hzl, -, -⟩ := hz
    have : (x₀.time : ℝ) - Tm ≤ (z.time : ℝ) := hzl
    rw [hx₀] at this
    linarith
  have hUt : ∀ z ∈ U, -(Tm : ℝ) - 1 + 1 ≤ (z.time : ℝ) := fun z hz => by
    linarith [hPt z hz.1]
  have hη : 0 < ((Δ : ℝ) - 2) / 2 := by linarith
  obtain ⟨Cm, hCm, hm⟩ := limitRowPoleParabolicMass hlim hZ (a := -(Tm : ℝ) - 1)
    (u := (t : ℝ)) (v := (t : ℝ)) (σ := 1) (by linarith) le_rfl ht0 one_pos
  obtain ⟨rb, Cs, hrb, hCs, hc⟩ := thm1528SublevelCoverPole.{u} (E := E) n Δ hn hΔ hΔn Y
    (A : ℝ≥0) Tm (((Δ : ℝ) - 2) / 2) hη
  have hnull := (radius_zero_local_nullity_of_sublevel_covers R.flow R.conjugate (n := n)
    (Δ := Δ) (u := (t : ℝ)) (v := (t : ℝ)) hI (hmem _ (by linarith [Tm.coe_nonneg])) one_pos
    hrb hCs hCm hη (by linarith) rad' U
    (fun q hq s hs r hr => by
      obtain ⟨hb, hle⟩ := hm q (hUt q hq) s hs r hr
      exact ⟨hb, by rwa [hn] at hle⟩)
    hUt
    (fun r hr => by
      obtain ⟨c, hcsub, hcard, hcov'⟩ := hc (truncRows Z)
        (fun j => (Z j).isGreatest_truncate) hlim (φ ∘ ψ) R _ hZ' a N hlt' hS' rad'
        (hrad' a N hlt' hS') haT x₀ hx₀ hbase r hr
      refine ⟨c, ?_, hcard, ?_⟩
      · intro q hq
        obtain ⟨⟨hqw, hqr⟩, hqP⟩ := hcsub hq
        exact ⟨⟨hqP, hqw.2⟩, hqr⟩
      · intro z hz hzr
        exact hcov' z ⟨⟨⟨by linarith [hPt z hz.1], hz.2⟩, hzr⟩, hz.1⟩)).2
    (by linarith) t ⟨le_rfl, le_rfl⟩
  refine measure_mono_null ?_ hnull
  rintro y ⟨hyP, hyw, hy0⟩
  exact ⟨⟨hyP, hyw.2⟩, hy0⟩

/-- **Theorem 15.28(b), every time, `Δ ≥ 3`** (l.4996): `Thm1528NullSliceEveryStatement`. -/
theorem thm1528NullSliceEvery {n Δ : ℕ} : Thm1528NullSliceEveryStatement.{u} E n Δ := by
  intro _ hn hΔ h3 Y Z hlim φ R C hZ a M hlt hS rad hrad t ht
  classical
  have hn1 : 1 ≤ n := hn ▸ Nat.pos_of_ne_zero (NeZero.ne _)
  have hΔ' : CanonicalSplittingRegularity.{u} n (min Δ (n + 2)) :=
    hΔ.mono_delta_sliceEvery (min_le_left _ _)
  have h3' : 3 ≤ min Δ (n + 2) := le_min h3 (by omega)
  have hZt : IsLimitRowSlabLimit (truncRows Z) φ R C := hZ
  obtain ⟨ψ, hψ, rad', hrad'⟩ := thm1528RadiusSelection Y (truncRows Z) hlim φ R C hZt
  have hmem : ∀ x : ℝ, x ≤ 0 → x ∈ R.times := fun x hx => (Set.ext_iff.mp hZ.2.1 x).2 hx
  have hconc : R.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) :=
    (hZ.2.2.2.1 (Iic 0) subset_rfl).concentrated
  obtain ⟨x0⟩ := nonempty_of_isProbabilityMeasure
    (R.conjugate.probability ⟨0, hmem 0 le_rfl⟩ : Measure (R.flow.Slice ⟨0, hmem 0 le_rfl⟩))
  let x₀ : R.flow.SpaceTime := ⟨⟨0, hmem 0 le_rfl⟩, x0⟩
  have hx₀ : (x₀.time : ℝ) = 0 := rfl
  obtain ⟨Tm, hTm⟩ : ∃ Tm : ℝ≥0, (Tm : ℝ) = -((a + (t : ℝ)) / 2) :=
    ⟨Real.toNNReal _, Real.coe_toNNReal _ (by linarith [ht.1, ht.2])⟩
  have hbase : (x₀.time : ℝ) - Tm ∈ R.times := hmem _ (by rw [hx₀]; linarith [Tm.coe_nonneg])
  have haT : a < -(Tm : ℝ) := by rw [hTm]; linarith [ht.1]
  have htl : -(Tm : ℝ) ≤ t := by rw [hTm]; linarith [ht.1]
  have hnull : (R.conjugate.probability t : Measure (R.flow.Slice t))
      {x | (⟨t, x⟩ : R.flow.SpaceTime) ∈ thm1528Star rad a} = 0 := by
    refine measure_mono_null (t := ⋃ A : ℕ, {y | (⟨t, y⟩ : R.flow.SpaceTime) ∈
        R.flow.parabolicNeighborhood x₀ (A : ℝ≥0) Tm 0 hbase ∧
        (⟨t, y⟩ : R.flow.SpaceTime) ∈ thm1528Star rad' a}) ?_
      (measure_iUnion_null fun A => thm1528NullSliceEvery_piece hn hΔ' (min_le_right _ _) h3'
        hlim hZ hψ hrad' a x₀ hx₀ Tm haT hbase A t htl ht.2)
    intro x hx
    obtain ⟨-, h0⟩ := hx
    have h0' : rad' (⟨t, x⟩ : R.flow.SpaceTime) = 0 :=
      truncRows_radius_zero hlim hZ hψ hrad' hlt hS hrad ⟨t, x⟩ ht h0
    have hy : (⟨(x₀.time : ℝ) - Tm, hbase⟩ : R.times) ≤ t := by
      change (x₀.time : ℝ) - Tm ≤ (t : ℝ)
      rw [hx₀, zero_sub]
      exact htl
    have hfin := kernelProbability_wassersteinOnePrimal_ne_top R.flow hconc
      ⟨(x₀.time : ℝ) - Tm, hbase⟩ x₀.time t (sub_le_self _ Tm.coe_nonneg) hy x₀.point x
    obtain ⟨A, hA⟩ := exists_nat_gt (wassersteinOnePrimal
      (R.flow.kernelProbability ⟨(x₀.time : ℝ) - Tm, hbase⟩ x₀.time
        (sub_le_self _ Tm.coe_nonneg) x₀.point)
      (R.flow.kernelProbability ⟨(x₀.time : ℝ) - Tm, hbase⟩ t hy x)).toReal
    have hlt' : wassersteinOnePrimal
        (R.flow.kernelProbability ⟨(x₀.time : ℝ) - Tm, hbase⟩ x₀.time
          (sub_le_self _ Tm.coe_nonneg) x₀.point)
        (R.flow.kernelProbability ⟨(x₀.time : ℝ) - Tm, hbase⟩ t hy x) < (A : ℝ≥0∞) := by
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

end RicciFlow.Bamler.Structure
