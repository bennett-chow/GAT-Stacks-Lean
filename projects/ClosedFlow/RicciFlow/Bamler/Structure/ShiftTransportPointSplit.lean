/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastBaseChangeTransportChildren
import RicciFlow.Bamler.MetricFlow.CorrespondenceWindowReindex
import RicciFlow.Bamler.MetricFlow.CorrespondenceAEIsometry

/-! # Child 6 of (a′): point convergence through truncation, shift, transport, extension

Bamler II, arXiv:2008.09298v2, Definition 6.10 (convergence of points within a
correspondence), Lemma 3.4 (parabolic rescaling) and Definition 3.7 (almost-everywhere flow
isometries); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex` lines 7123–7131.

`shiftTransportPoint_of_children` proves the frozen `ShiftTransportPointStatement` (child 6 of
`centredPastBaseChangeTransport'_of_children`) over three children, one per operation:

* (TS) `ShiftTransportPointTruncShiftStatement`: truncation to the pasts of the re-pointing
  times followed by the shift `t ↦ t + t₀`;
* (AE) `PointConvergesWithinTransportAEStatement` (generic): transport along almost-everywhere
  flow isometries defined at every time up to the points and carrying the points;
* (EX) `PointConvergesWithinExtendAmbientStatement` (generic): ambient extension by times
  that agree with the old ambient before the limit time.

The glue defines the transported shifted points `y o = ε o (Z' o)` and chains the three.
All three children are proved here (`shiftTransportPointTruncShift`,
`pointConvergesWithinTransportAE`, `pointConvergesWithinExtendAmbient`), so
`shiftTransportPoint : ShiftTransportPointStatement` holds without hypotheses.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped ENNReal NNReal Topology
universe u

namespace RicciFlow.Bamler.Structure

/-- **(TS) Truncation and shift of point convergence** (Bamler II Definition 6.10 with
Lemma 3.4). Points `Zc o` converging within `C`, before the re-pointing times `Tp o`, give the
shifted points `y o` (whose unshift is `Zc o`) converging within the truncation of `C` to the
pasts of the `Tp o` (ambient `A ∩ (P none)_{< Tp none}`, measurable), shifted by `t₀`, if every
time of `P o` before `Tp none` lies before `Tp o`.

*Why true (route).* `ShiftCorr.pointConvergesWithin_truncate` with `hdown` from the last
hypothesis, then `ShiftCorr.pointConvergesWithin_parabolicRescale`; the unshift of `y o` is
`Zc o` read in the restriction (`spaceTime_restrict_mk_sliceCongr`). Size: 40–80.

*Refute verdict.* Not vacuous: constant static pairs, `Tp o = 0`, `t₀ = 0`, `y o = Zc o`. -/
def ShiftTransportPointTruncShiftStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A)
    (Tp : ∀ o, (P o).times) (xp : ∀ o, (P o).flow.Slice (Tp o)) (t₀ : ℝ)
    (Zc : ∀ o, (P o).flow.SpaceTime) (hZlt : ∀ o, ((Zc o).time : ℝ) < Tp o)
    (y : ∀ o, (((P o).repointed (Tp o) (xp o)).parabolicRescale 1 t₀).flow.SpaceTime),
    C.PointConvergesWithin (fun o => (Zc o).time) (fun o => (Zc o).point) ∅ →
    (∀ o, (⟨parabolicPreTime (y o).time, ScaledMetric.val (y o).point⟩ :
        ((P o).repointed (Tp o) (xp o)).flow.SpaceTime) =
      ⟨⟨(Zc o).time, (Zc o).time.2, hZlt o⟩, (Zc o).point⟩) →
    (∀ o, ∀ s : ℝ, s < (Tp none : ℝ) → s ∈ (P o).times → s < (Tp o : ℝ)) →
    MeasurableSet (A ∩ ((P none).times ∩ Iio (Tp none : ℝ))) →
    ((C.truncate (fun o => (P o).times ∩ Iio (Tp o : ℝ)) (fun _ => inter_subset_left)
      (inter_subset_left : A ∩ ((P none).times ∩ Iio (Tp none : ℝ)) ⊆ A)).parabolicRescale 1
        t₀).PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅

/-- **(AE) Transport of point convergence along almost-everywhere flow isometries** (Bamler II
Definitions 3.7 and 6.10). Let `e o : G o ≅ F o` be almost-everywhere flow isometries, defined
at every time of `G o` up to the point `Z o`, and carrying `Z o` to `y o`. If the `y o` converge
within `C`, the `Z o` converge within `C` transported along the `e o`.

*Why true (route).* The terminal times agree. A compact window of the limit past of `Z none`
lies in `(e none).times`, hence in the limit past of `y none`. Take the exceptional sets of the
`y`-convergence together with the null set `⋃ o, I o \ (e o).times` (cut to the window):
outside it the transported truncations agree with the original ones and the transported
embedding times are the original ones. The backward kernel of `Z o` at a time `t ≤ t(Z o)` is
pushed by `(e o).iso.slice t` to the kernel of `y o` (`map_kernelProbability`), so the embedded
probabilities, hence the `W₁` costs, are the original ones. Size: 100–150.

*Refute verdict.* Not vacuous: identity isometries. Without the definition hypothesis the kernel
of `Z o` could not be transported at the times missing from `e o`, which need not be null in the
past of `Z o` after the exceptional sets are fixed. -/
def PointConvergesWithinTransportAEStatement : Prop :=
  ∀ {I K : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {G : ∀ o, MetricFlow.{u} (K o)}
    {A : Set ℝ} (C : MetricFlow.Correspondence.{u, u} F A)
    (e : ∀ o, AEFlowIsometry (G o) (F o)) (y : ∀ o, (F o).SpaceTime)
    (Z : ∀ o, (G o).SpaceTime),
    C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅ →
    (∀ o, ∀ s ∈ K o, s ≤ (Z o).time → s ∈ (e o).times) →
    (∀ o (h : ((Z o).time : ℝ) ∈ (e o).times),
      (⟨⟨(Z o).time, (e o).subset_right h⟩, (e o).iso.slice ⟨_, h⟩ (Z o).point⟩ :
        (F o).SpaceTime) = y o) →
    (C.transportAEFlowIsometry e).PointConvergesWithin (fun o => (Z o).time)
      (fun o => (Z o).point) ∅

/-- **(EX) Ambient extension of point convergence** (Bamler II Definition 6.10; the extended
ambient has empty fibres at the new times). Points converging within `C` converge within the
ambient extension `C.extendAmbient hAB`, if every new ambient time before the limit time is an
old one.

*Why true (route).* Every compact window `[a, b]` of the limit past lies before `T none`, so
`B ∩ [a, b] = A ∩ [a, b]`; the embedding times and the exceptional sets are unchanged, and the
`W₁` costs agree since the extension keeps cross-distances (`edist_extendAmbient_embedding`,
`wassersteinOnePrimal_map_le_of_edist_le`). Size: 40–80.

*Refute verdict.* Not vacuous: `B = A`. Without the hypothesis a window could meet a new
ambient time of positive measure, at which the limit has no embedding. -/
def PointConvergesWithinExtendAmbientStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A B : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} F A) (hAB : A ⊆ B) (T : ∀ o, I o)
    (x : ∀ o, (F o).Slice (T o)),
    (∀ s : ℝ, s < (T none : ℝ) → s ∈ B → s ∈ A) →
    C.PointConvergesWithin T x ∅ → (C.extendAmbient hAB).PointConvergesWithin T x ∅

/-- Point convergence along equal families of space-time points. -/
theorem ShiftTransportPointSplit.pointConvergesWithin_of_eq {I : Option ℕ → Set ℝ}
    {F : ∀ o, MetricFlow.{u} (I o)} {A : Set ℝ} {C : MetricFlow.Correspondence.{u, u} F A}
    {W W' : ∀ o, (F o).SpaceTime} (hW : W = W')
    (h : C.PointConvergesWithin (fun o => (W o).time) (fun o => (W o).point) ∅) :
    C.PointConvergesWithin (fun o => (W' o).time) (fun o => (W' o).point) ∅ := by
  subst hW
  exact h

/-- **(TS), proved.** -/
theorem shiftTransportPointTruncShift : ShiftTransportPointTruncShiftStatement.{u} := by
  intro I P A C Tp xp t₀ Zc hZlt y hconv hy hdown hmeas
  have hZ := ShiftCorr.pointConvergesWithin_truncate C (fun o => (P o).times ∩ Iio (Tp o : ℝ))
    (fun _ => inter_subset_left)
    (inter_subset_left : A ∩ ((P none).times ∩ Iio (Tp none : ℝ)) ⊆ A) hmeas
    (fun o => ⟨⟨(Zc o).time, (Zc o).time.2, hZlt o⟩, (Zc o).point⟩)
    (fun o s hs hsI => ⟨hsI, hdown o s hs.2.2 hsI⟩) hconv
  apply ShiftCorr.pointConvergesWithin_parabolicRescale
  exact ShiftTransportPointSplit.pointConvergesWithin_of_eq (funext hy).symm hZ

/-- Ambient extension does not increase the transport cost of embedded probabilities. -/
theorem ShiftTransportPointSplit.wassersteinOnePrimal_extendAmbient_le {ι : Type*}
    {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A B : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} F A) (hAB : A ⊆ B) (i j : ι) (t : C.commonTimes i j)
    (μ : ProbabilityMeasure ((F i).Slice (C.leftTime i j t)))
    (ν : ProbabilityMeasure ((F j).Slice (C.rightTime i j t))) :
    ProbabilityMeasure.wassersteinOnePrimal (μ.map ((C.extendAmbient hAB).embedding i ⟨t, t.2.1⟩))
        (ν.map ((C.extendAmbient hAB).embedding j ⟨t, t.2.2⟩)) ≤
      ProbabilityMeasure.wassersteinOnePrimal (μ.map (C.embedding i ⟨t, t.2.1⟩))
        (ν.map (C.embedding j ⟨t, t.2.2⟩)) :=
  ProbabilityMeasure.wassersteinOnePrimal_map_le_of_edist_le μ ν (C.isometry_embedding i _)
    (C.isometry_embedding j _) ((C.extendAmbient hAB).isometry_embedding i _)
    ((C.extendAmbient hAB).isometry_embedding j _) fun x y =>
      (MetricFlow.Correspondence.edist_extendAmbient_embedding C hAB i j t x y).le

/-- **(EX), proved.** -/
theorem pointConvergesWithinExtendAmbient : PointConvergesWithinExtendAmbientStatement.{u} := by
  intro I F A B C hAB T x hB h
  obtain ⟨ht, hc⟩ := (MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).1 h
  refine (MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).2 ⟨ht, fun a b hab => ?_⟩
  obtain ⟨h1, h2, E, hE, hev, hvol, hW⟩ := hc a b hab
  have hBA : B ∩ Icc a b = A ∩ Icc a b := by
    ext s
    exact ⟨fun hs => ⟨hB s (hab hs.2).2 hs.1, hs.2⟩, fun hs => ⟨hAB hs.1, hs.2⟩⟩
  refine ⟨h1, h2, E, fun n => ⟨(hE n).1, hBA ▸ (hE n).2⟩, ?_, hvol, ?_⟩
  · filter_upwards [hev] with n hn
    obtain ⟨-, hn2, hn3⟩ := hn
    refine ⟨fun t ht => absurd ht.1.1 (notMem_empty t), ?_, ?_⟩
    · rw [hBA]
      exact hn2
    · intro s hs
      rw [hBA] at hs
      have h3 := hn3 hs
      exact ⟨⟨h3.1.1, hAB h3.1.2.1, h3.1.2.2⟩, ⟨h3.2.1, hAB h3.2.2.1, h3.2.2.2⟩⟩
  · intro ε hε
    filter_upwards [hW ε hε] with n hn t htn ht0 hct htE
    have hct' : t ∈ (C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A)).commonTimes
        (some n) none :=
      ⟨⟨hct.1.1, hB t (hab hct.1.2.2).2 hct.1.2.1, hct.1.2.2⟩,
        ⟨hct.2.1, hB t (hab hct.1.2.2).2 hct.2.2.1, hct.2.2.2⟩⟩
    exact (ShiftTransportPointSplit.wassersteinOnePrimal_extendAmbient_le C hAB (some n) none
      ⟨t, hct.1.1, hct.2.1⟩ _ _).trans (hn t htn ht0 hct' htE)

/-- **(AE), proved.** -/
theorem pointConvergesWithinTransportAE : PointConvergesWithinTransportAEStatement.{u} := by
  intro I K F G A C e y Z h hdef hmap
  have hd : ∀ o, ((Z o).time : ℝ) ∈ (e o).times := fun o => hdef o _ (Z o).time.2 le_rfl
  obtain rfl : y = fun o => ⟨⟨(Z o).time, (e o).subset_right (hd o)⟩,
      (e o).iso.slice ⟨_, hd o⟩ (Z o).point⟩ := funext fun o => (hmap o (hd o)).symm
  obtain ⟨ht, hc⟩ := (MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).1 h
  refine (MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).2 ⟨ht, fun a b hab => ?_⟩
  have hab' : Icc a b ⊆ I none ∩ Iio ((Z none).time : ℝ) := fun s hs =>
    ⟨(e none).subset_right (hdef none s (hab hs).1 (hab hs).2.le), (hab hs).2⟩
  obtain ⟨-, -, E, hE, hev, hvol, hW⟩ := hc a b hab'
  let N : Set ℝ := ⋃ o, (I o \ (e o).times)
  have hN0 : volume N = 0 := measure_iUnion_null fun o => (e o).null_right
  have hN1 : volume (N ∩ (A ∩ Icc a b)) = 0 := measure_mono_null inter_subset_left hN0
  have he : ∀ o s, s ∉ N → s ∈ I o → s ∈ (e o).times := fun o s hs h1 => by
    by_contra hn
    exact hs (mem_iUnion.2 ⟨o, h1, hn⟩)
  have hmem : ∀ n o s, s ∈ (K o ∩ Iio ((Z o).time : ℝ) ∩ (A ∩ Icc a b)) \
      (E n ∪ (N ∩ (A ∩ Icc a b))) ↔
      s ∈ (I o ∩ Iio ((Z o).time : ℝ) ∩ (A ∩ Icc a b)) \ (E n ∪ (N ∩ (A ∩ Icc a b))) := by
    intro n o s
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨⟨(e o).subset_right (hdef o s h1 h2.le), h2⟩, h3⟩, h4⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨⟨(e o).subset_left (he o s (fun hN => h4 (Or.inr ⟨hN, h3⟩)) h1), h2⟩, h3⟩, h4⟩
  refine ⟨fun t ht => absurd ht.1 (notMem_empty t),
    Eventually.of_forall fun _ t ht => absurd ht.1 (notMem_empty t),
    fun n => E n ∪ (N ∩ (A ∩ Icc a b)), fun n => ⟨(hE n).1.union
      (NullMeasurableSet.of_null hN1), union_subset (hE n).2 inter_subset_right⟩, ?_, ?_, ?_⟩
  · filter_upwards [hev] with n hn
    obtain ⟨-, heq, hsub⟩ := hn
    refine ⟨fun t ht => absurd ht.1.1 (notMem_empty t), ?_, ?_⟩
    · ext s
      refine (hmem n (some n) s).trans (Iff.trans ?_ (hmem n none s).symm)
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨((Set.ext_iff.1 heq s).1 ⟨h1, fun h => h2 (Or.inl h)⟩).1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨((Set.ext_iff.1 heq s).2 ⟨h1, fun h => h2 (Or.inl h)⟩).1, h2⟩
    · intro s hs
      have hs' := (hmem n none s).1 hs
      have h1 := hsub ⟨hs'.1, fun h => hs'.2 (Or.inl h)⟩
      have hsN : s ∉ N := fun hN => hs.2 (Or.inr ⟨hN, hs.1.2⟩)
      exact ⟨⟨⟨h1.1.1, he _ s hsN (C.subset_domain _ h1.1.1)⟩, h1.1.2⟩,
        ⟨⟨h1.2.1, he _ s hsN (C.subset_domain _ h1.2.1)⟩, h1.2.2⟩⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvol (fun _ => zero_le)
      fun n => ?_
    calc volume (E n ∪ (N ∩ (A ∩ Icc a b))) ≤ volume (E n) + volume (N ∩ (A ∩ Icc a b)) :=
          measure_union_le _ _
      _ = volume (E n) := by rw [hN1, add_zero]
  · intro ε hε
    filter_upwards [hW ε hε] with n hn t htn ht0 hct htE
    have hk : ∀ o (h1 : t ∈ K o ∩ Iio ((Z o).time : ℝ)) (h2 : t ∈ C.times o)
        (h3 : t ∈ (e o).times),
        ((G o).kernelProbability ⟨t, h1.1⟩ (Z o).time h1.2.le (Z o).point).map
            (C.embedding o ⟨t, h2⟩ ∘ (e o).iso.slice ⟨t, h3⟩) =
          ((F o).kernelProbability ⟨t, C.subset_domain o h2⟩
            ⟨(Z o).time, (e o).subset_right (hd o)⟩ h1.2.le
            ((e o).iso.slice ⟨_, hd o⟩ (Z o).point)).map (C.embedding o ⟨t, h2⟩) := by
      intro o h1 h2 h3
      refine ((ProbabilityMeasure.map_map _ (C.measurable_embedding o ⟨t, h2⟩)
        ((e o).iso.measurable_slice ⟨t, h3⟩)).symm).trans ?_
      exact congrArg (fun q => q.map (C.embedding o ⟨t, h2⟩))
        ((e o).iso.map_kernelProbability ⟨t, h3⟩ ⟨(Z o).time, hd o⟩ h1.2.le (Z o).point)
    have key := hn t ⟨(e _).subset_right hct.1.1.2, htn.2⟩ ⟨(e _).subset_right hct.2.1.2, ht0.2⟩
      ⟨⟨hct.1.1.1, hct.1.2⟩, ⟨hct.2.1.1, hct.2.2⟩⟩ fun h => htE (Or.inl h)
    calc _ = _ := congrArg₂ ProbabilityMeasure.wassersteinOnePrimal
          (hk (some n) htn hct.1.1.1 hct.1.1.2) (hk none ht0 hct.2.1.1 hct.2.1.2)
      _ ≤ ε := key

/-- **Child 6 of (a′) over (TS), (AE), (EX)**. The shifted points `y o = ε o (Z' o)` converge
within the truncated shifted correspondence by (TS) (their unshift is `Zc o` by the carrying
hypothesis), the `Z' o` within its transport by (AE), and within the ambient extension by (EX).
The time hypothesis `t(Z' o) = t(Zc o) + t₀` is implied by the carrying hypothesis. -/
theorem shiftTransportPoint_of_children (hTS : ShiftTransportPointTruncShiftStatement.{u})
    (hAE : PointConvergesWithinTransportAEStatement.{u})
    (hEX : PointConvergesWithinExtendAmbientStatement.{u}) :
    ShiftTransportPointStatement.{u} := by
  intro I K P A C Tp xp t₀ G ε B hAB Zc hZlt Z' hconv _ hdef hmap hdown hmeas hB
  have hd : ∀ o, ((Z' o).time : ℝ) ∈ (ε o).times := fun o => hdef o _ (Z' o).time.2 le_rfl
  let y : ∀ o, (((P o).repointed (Tp o) (xp o)).parabolicRescale 1 t₀).flow.SpaceTime :=
    fun o => ⟨⟨(Z' o).time, (ε o).subset_right (hd o)⟩, (ε o).iso.slice ⟨_, hd o⟩ (Z' o).point⟩
  have h1 := hTS P C Tp xp t₀ Zc hZlt y hconv (fun o => hmap o (hd o)) hdown hmeas
  have h2 := hAE _ (fun o => (ε o).toAEFlowIsometry) y Z' h1 hdef (fun _ _ => rfl)
  exact hEX _ hAB _ _ hB h2

/-- **Child 6 of (a′), proved** (`ShiftTransportPointStatement`). -/
theorem shiftTransportPoint : ShiftTransportPointStatement.{u} :=
  shiftTransportPoint_of_children shiftTransportPointTruncShift pointConvergesWithinTransportAE
    pointConvergesWithinExtendAmbient

end RicciFlow.Bamler.Structure
