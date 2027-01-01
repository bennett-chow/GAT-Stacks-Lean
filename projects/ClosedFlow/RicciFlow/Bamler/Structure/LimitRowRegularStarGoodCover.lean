/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowWindowStarRadius
import RicciFlow.Bamler.Structure.SpacetimeCoverNullAe
import RicciFlow.Bamler.MetricFlow.SupportApproximation

/-! # The space-time cover of `𝒮*` on the windows of one good limit-row sequence

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_SS_dimension_bound_limit`
(a) at `Δ = 1` (Theorem 15.28(a)), with Lemma 15.16 (`Lem_tdrrm`) and Claim 15.17(a), for one
fixed slab limit `(φ, R, C)`.

* `IsLimitRowRadiusGood Z φ R C`: the sequence allows the definition of `r̃_Rm`
  (`∃ rad, Thm1528IsFullRadius Z φ R C rad`, the per-sequence conclusion of
  `Thm1528RadiusSelectionStatement`).
* `LimitRowWindowStarSpaceTimeCoverAtStatement Z φ R C`: on every window `(a, 0)` of every tail
  whose slabs start below `a`, `𝒮* = 𝒳 ∖ smoothSet` has a space-time cover with `Δ = 1`
  (`SetSpaceTimeCoverAt`).
* `limitRowWindowStarSpaceTimeCoverAt_of_pole` (**proved**): for rows ending at their pole and
  a good sequence, from `thm1528StarCoverPoleOne` (centres in `{r̃_Rm = 0}`) and
  `limitRowWindowStarRadiusZero` (`𝒮*` of the window lies in `{r̃_Rm = 0}`). The pieces are
  the window parts of `P*(x₀; A, T)`, `x₀` at time `0`, `T ↗ -a`, `A ∈ ℕ`.
* `LimitRowWindowStarSpaceTimeCoverGoodStatement E` (**child**): the same for general rows.

No `ℛ ⊆ ℛ*`, Nash-transfer or all-sequence null statement is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open scoped ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A good sequence**: `(φ, R, C)` allows the definition of `r̃_Rm` (`Lem_tdrrm`(a)) on all
windows, `∃ rad, Thm1528IsFullRadius Z φ R C rad`. -/
def IsLimitRowRadiusGood [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) : Prop :=
  ∃ rad : R.flow.SpaceTime → ℝ≥0∞, Thm1528IsFullRadius Z φ R C rad

/-- **The space-time cover of `𝒮*` on the windows of `(φ, R, C)`, `Δ = 1`**: for every window
`(a, 0)` and tail `M` whose slabs start below `a` and which satisfies `Setting`, the complement
of the window smooth set has a space-time cover with exponent `1`. -/
def LimitRowWindowStarSpaceTimeCoverAtStatement [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) : Prop :=
  ∀ (a : ℝ) (M : ℕ), (∀ j, (Z (φ (j + M))).shiftStart < a) →
    ∀ (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
      (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial),
      SetSpaceTimeCoverAt (limitRowWindow Z φ R M a none).flow
        {z | z ∉ smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0)
          hS.ordConnected_times hIn hS.regularPartsCompatible'}
        (Module.finrank ℝ E) 1

/-- The point of `R` underlying a point of the window limit flow. -/
def limitRowWindowToLimit [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y}
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
    (w : (limitRowWindow Z φ R M a none).flow.SpaceTime) : R.flow.SpaceTime :=
  ⟨⟨w.time.1, w.time.2.2⟩, w.point⟩

/-- The pole times `T_j = -a (j + 1) / (j + 2) ↗ -a` of the cover pieces. -/
def limitRowCoverTime (a : ℝ) (ha : a < 0) (j : ℕ) : ℝ≥0 :=
  ⟨-a * ((j + 1) / (j + 2)), (mul_pos (neg_pos.2 ha) (by positivity)).le⟩

/-- The cover times are positive. -/
theorem limitRowCoverTime_pos (a : ℝ) (ha : a < 0) (j : ℕ) :
    0 < (limitRowCoverTime a ha j : ℝ) :=
  mul_pos (neg_pos.2 ha) (by positivity)

/-- The cover times stay below `-a`. -/
theorem limitRowCoverTime_lt (a : ℝ) (ha : a < 0) (j : ℕ) :
    a < -(limitRowCoverTime a ha j : ℝ) := by
  change a < -(-a * ((j + 1) / (j + 2)))
  have h1 : ((j : ℝ) + 1) / ((j : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have h2 := mul_lt_mul_of_pos_left h1 (neg_pos.2 ha)
  linarith

/-- Every window time `t > a` lies above some `-T_j`. -/
theorem exists_limitRowCoverTime_le (a : ℝ) (ha : a < 0) {t : ℝ} (ht : a < t) :
    ∃ j : ℕ, -(limitRowCoverTime a ha j : ℝ) ≤ t := by
  have hd : 0 < t - a := by linarith
  obtain ⟨j, hj⟩ := exists_nat_gt ((-a) / (t - a))
  refine ⟨j, ?_⟩
  change -(-a * ((j + 1) / (j + 2))) ≤ t
  have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  rw [div_lt_iff₀ hd] at hj
  have key : -a * (((j : ℝ) + 1) / ((j : ℝ) + 2)) = -a - (-a) / ((j : ℝ) + 2) := by
    field_simp
    ring
  have hle : (-a) / ((j : ℝ) + 2) ≤ t - a := by
    rw [div_le_iff₀ hj2]
    nlinarith
  rw [key]
  linarith

/-- **The space-time cover of `𝒮*` on the windows of a good sequence, rows ending at their
pole.** -/
theorem limitRowWindowStarSpaceTimeCoverAt_of_pole [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hpole : ∀ i, IsGreatest (Z i).D.carrier (Z i).T)
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0)) {φ : ℕ → ℕ}
    {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    (hZ : IsLimitRowSlabLimit Z φ R C) (hgood : IsLimitRowRadiusGood Z φ R C) :
    LimitRowWindowStarSpaceTimeCoverAtStatement Z φ R C := by
  classical
  obtain ⟨rad, hrad⟩ := hgood
  intro a M hlt hS hIn
  have hR : R.times = Iic 0 := hZ.2.1
  have hmem : ∀ x : ℝ, x ≤ 0 → x ∈ R.times := fun x hx => by rw [hR]; exact hx
  have hconc : R.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) :=
    (hZ.2.2.2.1 (Iic 0) subset_rfl).concentrated
  obtain ⟨t₁, ht₁⟩ := (hIn none).nonempty
  have ha : a < 0 := ht₁.1.2.1.trans ht₁.1.2.2
  let x₀ : R.flow.SpaceTime :=
    ⟨⟨0, hmem 0 le_rfl⟩, (R.nonempty_slice ⟨0, hmem 0 le_rfl⟩).some⟩
  let Tn : ℕ → ℝ≥0 := limitRowCoverTime a ha
  have hbase : ∀ i, (x₀.time : ℝ) - Tn i ∈ R.times := fun i =>
    hmem _ (by change (0 : ℝ) - _ ≤ 0; linarith [limitRowCoverTime_pos a ha i])
  let P2 : ℕ → ℕ → Set (limitRowWindow Z φ R M a none).flow.SpaceTime := fun i k =>
    {w | limitRowWindowToLimit w ∈
      R.flow.parabolicNeighborhood x₀ (k : ℝ≥0) (Tn i) 0 (hbase i)}
  refine ⟨fun j => P2 (Nat.unpair j).1 (Nat.unpair j).2, ?_, ?_⟩
  · intro w _
    have ht := w.time.2.1.2
    obtain ⟨j₁, hj₁⟩ := exists_limitRowCoverTime_le a ha ht.1
    have hle : (⟨(x₀.time : ℝ) - Tn j₁, hbase j₁⟩ : R.times) ≤
        (limitRowWindowToLimit w).time := by
      change (0 : ℝ) - _ ≤ (w.time : ℝ)
      linarith
    obtain ⟨y⟩ := R.nonempty_slice ⟨(x₀.time : ℝ) - Tn j₁, hbase j₁⟩
    have hfin : wassersteinOnePrimal
        (R.flow.kernelProbability ⟨(x₀.time : ℝ) - Tn j₁, hbase j₁⟩ x₀.time
          (show (x₀.time : ℝ) - Tn j₁ ≤ x₀.time from sub_le_self _ (Tn j₁).coe_nonneg)
          x₀.point)
        (R.flow.kernelProbability ⟨(x₀.time : ℝ) - Tn j₁, hbase j₁⟩
          (limitRowWindowToLimit w).time hle (limitRowWindowToLimit w).point) ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (wassersteinOnePrimal_triangle _
        (Measure.dirac y).toProbabilityMeasure _)
      exact ENNReal.add_ne_top.2 ⟨R.flow.wassersteinOnePrimal_kernel_dirac_ne_top hconc _ _ _ _ _,
        R.flow.wassersteinOnePrimal_dirac_kernelProbability_ne_top hconc _ _ _ _ _⟩
    obtain ⟨j₂, hj₂⟩ := ENNReal.exists_nat_gt hfin
    refine mem_iUnion.2 ⟨Nat.pair j₁ j₂, ?_⟩
    simp only [Nat.unpair_pair]
    refine ⟨hle, ?_, ?_⟩
    · change (w.time : ℝ) ≤ 0 + ((0 : ℝ≥0) : ℝ)
      simp only [NNReal.coe_zero, add_zero]
      exact ht.2.le
    · simpa using hj₂
  · intro j
    suffices H : ∀ i k : ℕ, ∃ a' σ r₀ C₀ η : ℝ,
        a' ∈ (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times ∧ 0 < σ ∧ 0 < r₀ ∧ 0 ≤ C₀ ∧
        η < ((1 : ℕ) : ℝ) ∧
        (∀ z ∈ P2 i k, a' + σ ≤ (z.time : ℝ)) ∧
        ∀ r : ℝ≥0, (r : ℝ) ∈ Ioc (0 : ℝ) r₀ →
          ∃ c : Finset (limitRowWindow Z φ R M a none).flow.SpaceTime,
            (c : Set (limitRowWindow Z φ R M a none).flow.SpaceTime) ⊆ P2 i k ∧
            (c.card : ℝ) ≤
              C₀ * (r : ℝ) ^ (-(Module.finrank ℝ E : ℝ) - 2 + ((1 : ℕ) : ℝ) - η) ∧
            ∀ z ∈ P2 i k, z ∈ {z | z ∉ smoothSet (limitRowWindowCorrespondence Z φ R C M a)
                (∅ ∩ Ioo a 0) hS.ordConnected_times hIn hS.regularPartsCompatible'} →
              ∃ q ∈ c, ∃ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈
                  (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times,
                z ∈ (limitRowWindow Z φ R M a none).flow.parabolicNeighborhood q r (r ^ 2)
                  (r ^ 2) hb from H _ _
    intro i k
    have hT0 := limitRowCoverTime_pos a ha i
    have hTa := limitRowCoverTime_lt a ha i
    obtain ⟨rbar, Cst, hrbar, hCst, hcov⟩ := thm1528StarCoverPoleOne (E := E)
      (n := Module.finrank ℝ E) rfl Y (k : ℝ≥0) (Tn i) (1 / 2) (by norm_num)
    have hσ : 0 < (-(Tn i : ℝ) - a) / 2 := by linarith
    refine ⟨(a - Tn i) / 2, (-(Tn i : ℝ) - a) / 2, min rbar (min ((-(Tn i : ℝ) - a) / 2) 1),
      Cst, 1 / 2, ⟨⟨?_, ?_, ?_⟩, hmem _ ?_⟩, hσ, lt_min hrbar (lt_min hσ one_pos), hCst,
      by norm_num, ?_, ?_⟩
    · change (a - Tn i) / 2 ≤ 0
      linarith
    · linarith
    · linarith
    · linarith
    · rintro z ⟨hy, -, -⟩
      have hy' : (0 : ℝ) - Tn i ≤ (z.time : ℝ) := hy
      linarith
    · intro r hr
      have hr' : (r : ℝ) ∈ Ioc (0 : ℝ) rbar := ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
      have hrσ : (r : ℝ) ≤ (-(Tn i : ℝ) - a) / 2 :=
        hr.2.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hr1 : (r : ℝ) ≤ 1 := hr.2.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hr2 : ((r ^ 2 : ℝ≥0) : ℝ) ≤ (-(Tn i : ℝ) - a) / 2 := by
        push_cast
        nlinarith [hr.1]
      obtain ⟨c, hcsub, hcard, hcov'⟩ := hcov Z hpole hlim φ R C hZ a M hlt hS rad
        (hrad a M hlt hS) hTa x₀ rfl (hbase i) r hr'
      let toW : c → (limitRowWindow Z φ R M a none).flow.SpaceTime := fun q =>
        limitRowWindowPoint Z φ R M a q.1.time.2 (hcsub q.2).1.1 q.1.point
      refine ⟨c.attach.image toW, ?_, ?_, ?_⟩
      · intro w hw
        obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hw
        exact (hcsub q.2).2
      · have h1 : ((c.attach.image toW).card : ℝ) ≤ c.card := by
          exact_mod_cast Finset.card_image_le.trans (Finset.card_attach).le
        exact h1.trans hcard
      · intro w hwU hwB
        have hsw : ((limitRowWindowToLimit w).time : ℝ) ∈ Ioo a 0 := w.time.2.1.2
        have h0 : rad (limitRowWindowToLimit w) = 0 :=
          limitRowWindowStarRadiusZero Y Z hlim φ R C hZ a M hlt hS hIn rad
            (hrad a M hlt hS) (limitRowWindowToLimit w) hsw hwB
        obtain ⟨q, hq, hb, hwq⟩ := hcov' (limitRowWindowToLimit w) ⟨⟨hsw, h0⟩, hwU⟩
        have hqa : (q.time : ℝ) ∈ Ioo a 0 := (hcsub hq).1.1
        obtain ⟨hqt, -, -⟩ := (hcsub hq).2
        have hqt' : (0 : ℝ) - Tn i ≤ (q.time : ℝ) := hqt
        refine ⟨toW ⟨q, hq⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _),
          ⟨⟨?_, ?_, ?_⟩, hb⟩, hwq⟩
        · change (q.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ≤ 0
          linarith [hqa.2, (r ^ 2 : ℝ≥0).coe_nonneg]
        · change a < (q.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ)
          linarith
        · change (q.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) < 0
          linarith [hqa.2, (r ^ 2 : ℝ≥0).coe_nonneg]

variable (E) in
/-- **Child: the space-time cover of `𝒮*` on the windows of a good sequence, general rows.**
The form of `limitRowWindowStarSpaceTimeCoverAt_of_pole` without the pole premise
`IsGreatest (Z i).D.carrier (Z i).T`.

*Why true.* The window data (slab pairs on `[shiftStart, 0]`, the correspondence and the smooth
set) only see the rows at times `≤ T_i`; for the rows truncated at their pole time the cover is
`limitRowWindowStarSpaceTimeCoverAt_of_pole` (on a good subsequence of the truncated rows, by
`thm1528RadiusSelection`). The open part is the transport of the window data and of the
smooth set from the truncated rows to the original ones (the source's setting is
`I_i = (-T_i, 0]`, `subsec_setup_limit`, l.4475). -/
def LimitRowWindowStarSpaceTimeCoverGoodStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → IsLimitRowRadiusGood Z φ R C →
      LimitRowWindowStarSpaceTimeCoverAtStatement Z φ R C

end RicciFlow.Bamler.Structure
