/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredBaseChangeFlowIsometryChildren
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitShiftCorrespondenceTools
import RicciFlow.Bamler.Structure.MetricFlowRescaleFutureContinuousCore
import RicciFlow.Bamler.MetricFlow.CorrespondenceAEIsometry
import RicciFlow.Bamler.MetricFlow.PairEnlargeAmbient
import RicciFlow.Bamler.MetricFlow.FutureContinuityRestrict
import RicciFlow.Bamler.MetricFlow.ConjugateEvolution

/-! # Child (c) of K1: transport of the base-row `𝔽`-convergence

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7123
(`SYNChangeBaseConv`); Bamler II, arXiv:2008.09298v2, `synthflow31-arxiv-2.tex`, Definitions 5.1,
5.4, 5.5, 6.7 and the parabolic rescaling of correspondences (Section 6.8).

`centredBaseRowTransport` proves `CentredBaseRowTransportStatement` over child (b)
(`CentredBaseRowSlabIdentificationStatement`, taken as the premise of the statement), with
`Q = R'_{< 0}` shifted by `-1/2` (`RowTransport.shiftedPast`) and the correspondence
`C'` shifted by `-1/2` and transported along the per-row isometries of (b), composed with the
identification of the shifted slab restricted to `[s, 0)` with the shifted slab.

The planned split is followed with the generic pieces proved here:

* (c1 + c2) `RowTransport.convergesWithinOnCompacts_shift_transport`: an `𝔽`-convergence on
  compacts with `J = ∅`, shifted by `t₀` (`Correspondence.parabolicRescale 1 t₀`) and transported
  along almost-always pair isometries `G o ≅ (P o)^{1, t₀}`, is an `𝔽`-convergence of the `G o`;
* (c3) `RowTransport.shiftedPast` and its lemmas: times, H-concentration, future continuity,
  the identity isometry with `R'_{< 0}` shifted, and the almost-always isometry with `R'`
  shifted.

No sorry; every child is proved.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped ENNReal NNReal Topology
universe u v uE

namespace RicciFlow.Bamler.Structure

namespace RowTransport

/-! ## Generic tools -/

/-- Membership in a time shift at scale `1`. -/
theorem mem_parabolicTimes_one_iff {X : Set ℝ} {t₀ s : ℝ} :
    s ∈ parabolicTimes X 1 t₀ ↔ s - t₀ ∈ X := by
  simp only [mem_parabolicTimes, NNReal.coe_one, one_pow, div_one]

/-- The within-distance in a time restriction depends on the restricting set only. -/
theorem fDistanceWithin_restrictTime_congr {ι : Type*} {I : ι → Set ℝ}
    {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ} (C : MetricFlow.Correspondence.{u, v} F A)
    {B₁ B₂ : Set ℝ} (h₁ : B₁ ⊆ A) (h₂ : B₂ ⊆ A) (hB : B₁ = B₂) (i j : ι)
    (μ : (F i).ConjugateHeatFlow) (ν : (F j).ConjugateHeatFlow) (J : Set ℝ) :
    (C.restrictTime h₁).fDistanceWithin i j μ ν J =
      (C.restrictTime h₂).fDistanceWithin i j μ ν J := by
  subst hB
  rfl

/-- An almost-always pair isometry carries the restricted distinguished flow of the source to
that of the target: the compatibility hypothesis of the transport of correspondences. -/
theorem aeIsometry_mapConjugateHeatFlow {I K : Set ℝ} {P : MetricFlowPair.{u} I}
    {Q : MetricFlowPair.{u} K} (φ : AEIsometry P Q) :
    φ.iso.mapConjugateHeatFlow (P.conjugate.restrict _ φ.subset_left) =
      Q.conjugate.restrict _ φ.subset_right :=
  MetricFlow.ConjugateHeatFlow.ext _ fun t =>
    Subtype.ext ((FlowIsometry.mapConjugateHeatFlow_probability _ _ t).trans
      (φ.map_probability t))

/-- Times of a pair below `b` that lie in `W`, up to the single time `b`. -/
theorem volume_times_diff_inter {I W : Set ℝ} (P : MetricFlowPair.{u} I) {b : ℝ}
    (hI : ∀ t ∈ I, t ≤ b) (hW : ∀ t ∈ I, t < b → t ∈ W) :
    volume (P.times \ (W ∩ P.times)) = 0 := by
  refine measure_mono_null (t := {b}) (fun t ht => ?_) (measure_singleton b)
  have htI := P.subset ht.1
  rcases (hI t htI).lt_or_eq with hlt | heq
  · exact absurd ⟨hW t htI hlt, ht.1⟩ ht.2
  · exact heq

/-- **Restricting before a time shift is almost always the time shift.** For a pair `P` and a
subset `J` of its ambient set containing almost every actual time, the identity slice maps form an
almost-always pair isometry `(P_J)^{1, t₀} ≅ P^{1, t₀}`, defined at every time of `(P_J)^{1, t₀}`
(Bamler II Definition 3.7 and Lemma 3.4; `ShiftCorr.rescaleRestrictIso`). -/
def restrictRescaleAEIsometry {I J : Set ℝ} (P : MetricFlowPair.{u} I) (hJ : J ⊆ I)
    (hnull : volume (P.times \ (J ∩ P.times)) = 0) (t₀ : ℝ) :
    AEIsometry ((P.restrict hJ).parabolicRescale 1 t₀) (P.parabolicRescale 1 t₀) where
  times := parabolicTimes (J ∩ P.times) 1 t₀
  subset_left := subset_rfl
  subset_right := parabolicTimes_mono inter_subset_right
  null_left := by simp
  null_right := by
    rw [MetricFlowPair.parabolicRescale_times, ← parabolicTimes_diff]
    exact volume_parabolicTimes_eq_zero hnull
  iso := ShiftCorr.rescaleRestrictIso P.flow 1 t₀ inter_subset_right subset_rfl
    (parabolicTimes_mono inter_subset_right)
  map_probability _ := Measure.map_id

/-! ## (c1 + c2) Shift and transport of an `𝔽`-convergence on compacts -/

/-- **Child (c1 + c2): shift and transport of an `𝔽`-convergence on compacts** (Bamler II,
Definitions 5.4, 5.5 and 6.1 in the compact-interval form; the rescaling law of Section 6.8 at
scale `1`; Definition 3.7). Let pairs `P o` converge on compact time-intervals within `C` with
`J = ∅`. Let `G o` be pairs with almost-always pair isometries `e o : G o ≅ (P o)^{1, t₀}` (the
time shift by `t₀`). Suppose the limit domain `K none` of the `G` lies in the shifted limit
domain of the `P`, and that a time of `K none` whose unshifted time is a time of `I (some n)`
lies in `K (some n)`. Then the `G o` converge on compacts with `J = ∅` within the shifted
correspondence `C^{1, t₀}` transported along the `e o`.

*Route (proved).* A compact `[a, b] ⊆ K none` unshifts to `[a - t₀, b - t₀] ⊆ I none`. The
null-time and eventual-inclusion clauses transfer through the shift. The within-distance of
the `G` on `[a, b]` is at most that of the shifted `P` in the shifted correspondence
(`fDistanceWithin_restrictTime_transportAEFlowIsometry_le`, null-time absorption, with the
compatibility `aeIsometry_mapConjugateHeatFlow`), which equals the distance of the `P` on
`[a - t₀, b - t₀]` (`Correspondence.fDistanceWithin_parabolicRescale`; the time restriction
commutes with the shift definitionally once the restricting sets agree). Size: about 50 lines.

*Refute verdict.* Not vacuous: constant static pairs with the identity isometries. No junk
values: the transported correspondence embeds `G o` exactly at the times of `C^{1, t₀}` where
`e o` is defined, and only `J = ∅` is retained, so missing null times are absorbed in the
exceptional sets. Quantifier order: one correspondence for all windows; the hypotheses on `K`
are pointwise in time and uniform in `n`. -/
theorem convergesWithinOnCompacts_shift_transport {I K : Option ℕ → Set ℝ}
    {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    (hC : ConvergesWithinOnCompacts P C ∅) (t₀ : ℝ) (G : ∀ o, MetricFlowPair.{u} (K o))
    (e : ∀ o, AEIsometry (G o) ((P o).parabolicRescale 1 t₀))
    (hK : ∀ t ∈ K none, t - t₀ ∈ I none)
    (hKn : ∀ n, ∀ t ∈ K none, t - t₀ ∈ I (some n) → t ∈ K (some n)) :
    ConvergesWithinOnCompacts G ((C.parabolicRescale 1 t₀).transportAEFlowIsometry
      fun o => (e o).toAEFlowIsometry) ∅ := by
  intro a b hab
  have hab' : Icc (a - t₀) (b - t₀) ⊆ I none := fun s hs => by
    have h := hK (s + t₀) (hab (show s + t₀ ∈ Icc a b from
      ⟨by linarith [hs.1], by linarith [hs.2]⟩))
    rwa [add_sub_cancel_right] at h
  obtain ⟨hnull, hev, hlim⟩ := hC (a - t₀) (b - t₀) hab'
  have hW : parabolicTimes A 1 t₀ ∩ Icc a b =
      parabolicTimes (A ∩ Icc (a - t₀) (b - t₀)) 1 t₀ := by
    ext s
    simp only [mem_inter_iff, mem_parabolicTimes_one_iff, mem_Icc]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, by linarith, by linarith⟩
  refine ⟨?_, ?_, ?_⟩
  · refine measure_mono_null (t := parabolicTimes (Icc (a - t₀) (b - t₀) \ A) 1 t₀)
      (fun s hs => ?_) (volume_parabolicTimes_eq_zero hnull)
    rw [mem_parabolicTimes_one_iff]
    exact ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩,
      fun h => hs.2 (mem_parabolicTimes_one_iff.mpr h)⟩
  · filter_upwards [hev] with n hn
    refine ⟨fun s hs => hKn n s (hab hs) (hn.1 (show s - t₀ ∈ Icc (a - t₀) (b - t₀) from
      ⟨by linarith [hs.1], by linarith [hs.2]⟩)), fun s hs => absurd hs.1 (notMem_empty s)⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) fun n => ?_
    simp only [empty_inter]
    calc _ ≤ _ := MetricFlow.Correspondence.fDistanceWithin_restrictTime_transportAEFlowIsometry_le
            (C.parabolicRescale 1 t₀) (fun o => (e o).toAEFlowIsometry)
            (inter_subset_left : parabolicTimes A 1 t₀ ∩ Icc a b ⊆ parabolicTimes A 1 t₀)
            (some n) none ((P (some n)).parabolicRescale 1 t₀).conjugate
            ((P none).parabolicRescale 1 t₀).conjugate (G (some n)).conjugate (G none).conjugate
            (aeIsometry_mapConjugateHeatFlow (e (some n)))
            (aeIsometry_mapConjugateHeatFlow (e none))
      _ = _ := fDistanceWithin_restrictTime_congr (C.parabolicRescale 1 t₀)
            (inter_subset_left : parabolicTimes A 1 t₀ ∩ Icc a b ⊆ parabolicTimes A 1 t₀)
            (parabolicTimes_mono (inter_subset_left : A ∩ Icc (a - t₀) (b - t₀) ⊆ A)) hW
            (some n) none _ _ ∅
      _ = ((1 : ℝ≥0) : ℝ≥0∞) * _ := MetricFlow.Correspondence.fDistanceWithin_parabolicRescale 1 t₀
            (C := C.restrictTime (inter_subset_left : A ∩ Icc (a - t₀) (b - t₀) ⊆ A))
            (i := some n) (j := none) (μ := (P (some n)).conjugate) (ν := (P none).conjugate)
            (J := ∅)
      _ = _ := by rw [ENNReal.coe_one, one_mul]

/-! ## (c3) The shifted past of the base limit -/

/-- **The shifted past** `Q = R_{< 0}` shifted by `-1/2`, over the ambient `(-∞, 0] ∩ (-∞, T)`
with `T = -1/2` (the time of the limit point). -/
def shiftedPast (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (T : ℝ) (hT : T = -1 / 2) :
    MetricFlowPair.{u} (Iic (0 : ℝ) ∩ Iio T) :=
  ((R.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ Iic 0)).parabolicRescale 1
    (-1 / 2)).enlargeAmbient
    (fun t ht => by
      rw [mem_parabolicTimes_one_iff, mem_Iio] at ht
      refine ⟨mem_Iic.mpr (by linarith), mem_Iio.mpr ?_⟩
      rw [hT]
      linarith)
    (by
      refine measure_mono_null (t := ∅) (fun t ht => ?_) measure_empty
      have h2 : t < T := ht.1.2
      rw [hT] at h2
      exact ht.2 (mem_parabolicTimes_one_iff.mpr (mem_Iio.mpr (by linarith))))

/-- **Child (c3a): the times of the shifted past** are all of `(-∞, 0] ∩ (-∞, -1/2)` when
`R` is defined at every time of `(-∞, 0]` (Bamler III line 7123: `R'_{< 0}` shifted).

*Route (proved).* The times are the shift of `(-∞, 0) ∩ R.times = (-∞, 0)`. Size: 10 lines.
*Refute verdict.* Uses `R.times = Iic 0`; without it the times are only conull. -/
theorem shiftedPast_times (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (T : ℝ) (hT : T = -1 / 2)
    (hR : R.times = Iic 0) : (shiftedPast R T hT).times = Iic (0 : ℝ) ∩ Iio T := by
  ext t
  change t ∈ parabolicTimes (Iio 0 ∩ R.times) 1 (-1 / 2) ↔ _
  rw [mem_parabolicTimes_one_iff, hR, hT]
  simp only [mem_inter_iff, mem_Iio, mem_Iic]
  constructor
  · rintro ⟨h1, -⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨-, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- **Child (c3b): H-concentration of the shifted past** (Bamler II Remark 3.22: restriction
and the time shift keep `H`). Size: 5 lines. *Refute verdict.* Same `H`; no scale change. -/
theorem shiftedPast_isHConcentrated (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (T : ℝ)
    (hT : T = -1 / 2) {H : ℝ≥0} (hH : R.flow.IsHConcentrated H) :
    (shiftedPast R T hT).flow.IsHConcentrated H :=
  (isHConcentrated_parabolicRescale_iff
    (R.flow.restrict (inter_subset_right : Iio (0 : ℝ) ∩ R.times ⊆ R.times)) 1 (-1 / 2) H).mpr
    (IsHConcentrated.restrict _ hH _)

/-- **Child (c3c): future continuity of the shifted past** (Bamler II Definition 4.7; future
continuity survives any time restriction and the time shift). Size: 5 lines.
*Refute verdict.* Future continuity at a time only uses later times of the restricted flow, so
removing the top time `0` (shifted `-1/2`) costs nothing. -/
theorem shiftedPast_isFutureContinuous (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (T : ℝ)
    (hT : T = -1 / 2) (hR : R.flow.IsFutureContinuous) :
    (shiftedPast R T hT).flow.IsFutureContinuous :=
  IsFutureContinuous.parabolicRescale (c := 1) (t₀ := -1 / 2)
    (F := R.flow.restrict (inter_subset_right : Iio (0 : ℝ) ∩ R.times ⊆ R.times))
    fun t => IsFutureContinuousAt.restrict R.flow inter_subset_right t (hR _)

/-- **Child (c3d): the shifted past is `R_{< 0}` shifted**, by the identity slice maps, over
the base-change window `t < -1/2`. Size: 5 lines. *Refute verdict.* Both sides are the same
slices of `R` at time `t + 1/2 < 0`; no junk. -/
theorem shiftedPast_flowIsometry (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (T : ℝ)
    (hT : T = -1 / 2) (hR : R.times = Iic 0) (hW : baseChangeTimes ⊆ (shiftedPast R T hT).times) :
    Nonempty (MetricFlow.FlowIsometry ((shiftedPast R T hT).flow.restrict hW)
      ((R.flow.restrict ((Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ Iic 0).trans
        hR.symm.subset)).parabolicRescale 1 (-1 / 2))) :=
  ⟨{ slice := fun _ => IsometryEquiv.refl _
     map_kernel := fun _ _ _ _ => Measure.map_id }⟩

/-- **Child (c3e): the shifted past is almost always `R` shifted**, as pairs (identity slice
maps; the missing time is the shifted top time `-1/2`). Size: 5 lines. -/
def shiftedPastAEIsometry (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (T : ℝ) (hT : T = -1 / 2) :
    AEIsometry (shiftedPast R T hT) (R.parabolicRescale 1 (-1 / 2)) :=
  let φ₀ := restrictRescaleAEIsometry R (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ Iic 0)
    (volume_times_diff_inter R (b := 0) (fun _ ht => mem_Iic.mp ht)
      (fun _ _ ht => mem_Iio.mpr ht)) (-1 / 2)
  ⟨φ₀.toAEFlowIsometry, φ₀.map_probability⟩

end RowTransport

open RowTransport

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child (c) of K1, proved over child (b)** (`CentredBaseRowTransportStatement`; Bamler III
line 7123). `Q = R'_{< 0}` shifted by `-1/2` (`shiftedPast`); the correspondence is `C'` shifted
by `-1/2` and transported along the row isometries of (b) composed with
`restrictRescaleAEIsometry` (the base slab restricted to `[s, 0)` is almost always the base slab),
and along `shiftedPastAEIsometry` at the limit. The forward slab starts `1/2` before the shifted
base slab (`shiftStart` of the tolerances `(1/2 + δ⁻¹)⁻¹` and `δ`), which gives the eventual
inclusion of compact windows. -/
theorem centredBaseRowTransport : CentredBaseRowTransportStatement.{u} E := by
  intro hrow _ hdim A X e y w T₀ L z p B δ D h Y hent Y' hent' φ R κ hκ q hq xs hxs κ' hκ' R'
    C' hlim'
  have hR' : R'.times = Iic 0 := hlim'.2.1
  have hb := fun n => hrow hdim A X e y w T₀ L z p B δ D h Y hent Y' hent' (φ (κ (κ' n)))
    (xs (κ' n)) (hxs (κ' n)).1 (hxs (κ' n)).2
  let eF : ∀ o, AEIsometry (withLimit (centredRepointedFamily (h.limitRow Y hent) φ R κ q xs κ')
      (shiftedPast R' (q.time : ℝ) hq) o)
      ((limitRowFamily (h.baseRow Y' hent') ((φ ∘ κ) ∘ κ') R' o).parabolicRescale 1 (-1 / 2)) :=
    fun o => match o with
    | none => shiftedPastAEIsometry R' (q.time : ℝ) hq
    | some n => (hb n).choose.trans (restrictRescaleAEIsometry _ Ico_subset_Icc_self
        (volume_times_diff_inter _ (fun _ ht => ht.2) (fun _ ht h2 => ⟨ht.1, h2⟩)) (-1 / 2))
  have hK : ∀ t ∈ (Iic (0 : ℝ) ∩ Iio (q.time : ℝ)), t - -1 / 2 ∈ Iic (0 : ℝ) := by
    rintro t ⟨-, ht⟩
    rw [mem_Iio, hq] at ht
    rw [mem_Iic]
    linarith
  have hKn : ∀ n : ℕ, ∀ t ∈ (Iic (0 : ℝ) ∩ Iio (q.time : ℝ)),
      t - -1 / 2 ∈ Icc (h.baseRow Y' hent' (φ (κ (κ' n)))).shiftStart 0 →
      t ∈ Icc (h.limitRow Y hent (φ (κ (κ' n)))).shiftStart 0 ∩ Iio ((xs (κ' n)).time : ℝ) := by
    rintro n t ⟨-, ht⟩ ⟨hs1, hs2⟩
    rw [mem_Iio, hq] at ht
    have hsf : (h.limitRow Y hent (φ (κ (κ' n)))).shiftStart =
        (h.baseRow Y' hent' (φ (κ (κ' n)))).shiftStart - 1 / 2 := by
      simp only [LimitRow.shiftStart, splittingStart, inv_inv, one_pow, mul_one]
      ring
    refine ⟨⟨by rw [hsf]; linarith, by linarith⟩, ?_⟩
    rw [mem_Iio, (hxs (κ' n)).1]
    exact ht
  exact ⟨shiftedPast R' (q.time : ℝ) hq, shiftedPast_times R' _ hq hR',
    ⟨_, shiftedPast_isHConcentrated R' _ hq (hlim'.2.2.2.1 (Iic 0) subset_rfl).concentrated⟩,
    shiftedPast_isFutureContinuous R' _ hq hlim'.2.2.1,
    ⟨_, _, convergesWithinOnCompacts_shift_transport hlim'.2.2.2.2.2.2.2 (-1 / 2) _ eF hK hKn⟩,
    fun hW => shiftedPast_flowIsometry R' _ hq hR' hW⟩

end RicciFlow.Bamler.Structure
