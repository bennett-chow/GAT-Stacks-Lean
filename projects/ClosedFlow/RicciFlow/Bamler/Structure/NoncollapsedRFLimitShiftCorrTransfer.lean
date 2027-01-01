/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitShiftCorrTransferTools
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitShiftCorrespondenceCompacts

/-! # The transfer into the shifted correspondence

Bamler III, arXiv:2009.03243v2, `subsec_setup_limit` (l.4471–4480).

`shiftCorrTransfer` proves `ShiftCorrTransferStatement`
(`NoncollapsedRFLimitShiftCorrespondence.lean`). For a family `X` converging within
`𝔉 ∘ κ (ψ · + N)` to a point before `T`, the shifted family `X'` has, eventually, the same points
of `M` at the times shifted by `-T` (`ShiftCorr.shiftLift`), and is junk at the finitely many
row times not before `T`. Its convergence within `ShiftCorr.corr ∘ ψ` is, in turn: transport
along `ShiftCorr.isos` (`pointConvergesWithin_transportFlowIsometry_iff`), truncation to the
shifted times (`ShiftCorr.pointConvergesWithin_truncate`), the rescaling at scale `1` and shift
`-T` (`ShiftCorr.pointConvergesWithin_parabolicRescale`), a finite change of the family
(`PointConvergesWithin.congr_eventually`) and the reindexing `κ (ψ · + N)`.

The closing results `noncollapsedRFLimitShiftCorrespondence` and `noncollapsedRFLimitShiftLimit`
follow from `noncollapsedRFLimitShiftCorrespondence_of_transfer` and
`noncollapsedRFLimitShiftLimit_of_transfer`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.Correspondence
open scoped NNReal ENNReal Topology

namespace RicciFlow.Bamler.Structure.ShiftCorr

open SmoothSeq NoncollapsedRFLimit

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
  (κ : ℕ → ℕ) (T : ℝ) (N : ℕ)
  (X₀ : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).flow.SpaceTime)
  (hX₀T : ((X₀ none).time : ℝ) = T)
  (hT : ∀ k, T ∈ limitTimes (L.toSmoothSeq.T (κ (k + N))))

/-- **The shift of a point** of `𝔉 ∘ κ (· + N)` at a time `t` with `t - T` a shifted time: the
point at `t - T`, through `ShiftCorr.isos`. -/
def shiftLift (o : Option ℕ)
    (w : (pairFamily L.toSmoothSeq Tinf L.limit (o.map fun k => κ (k + N))).flow.SpaceTime)
    (h : (w.time : ℝ) - T ∈ (newPair L κ T N X₀ hX₀T hT o).times) :
    (newPair L κ T N X₀ hX₀T hT o).flow.SpaceTime :=
  ⟨⟨(w.time : ℝ) - T, h⟩, ((isos L κ T N X₀ hX₀T hT o).slice ⟨_, h⟩).symm
    (ScaledMetric.mk
      ((pairFamily L.toSmoothSeq Tinf L.limit (o.map fun k => κ (k + N))).flow.sliceCongr
      (Subtype.ext (by
        change (w.time : ℝ) = ((w.time : ℝ) - T - -T) / ((1 : ℝ≥0) : ℝ) ^ 2
        rw [preTime_one, add_sub_cancel])) w.point))⟩

/-- The point of `𝔉 ∘ κ (· + N)` of a point of the shifted family, through `ShiftCorr.isos`. -/
def toOrig (o : Option ℕ) (z : (newPair L κ T N X₀ hX₀T hT o).flow.SpaceTime) :
    (pairFamily L.toSmoothSeq Tinf L.limit (o.map fun k => κ (k + N))).flow.SpaceTime :=
  ⟨parabolicPreTime (⟨(z.time : ℝ), newPair_times_subset L κ T N X₀ hX₀T hT o z.time.2⟩ :
      parabolicTimes _ 1 (-T)),
    ((pairFamily L.toSmoothSeq Tinf L.limit (o.map fun k => κ (k + N))).flow.parabolicRescaleEquiv
      1 (-T) _).symm ((isos L κ T N X₀ hX₀T hT o).slice z.time z.point)⟩

/-- `toOrig` undoes `shiftLift`. -/
theorem toOrig_shiftLift (o : Option ℕ)
    (w : (pairFamily L.toSmoothSeq Tinf L.limit (o.map fun k => κ (k + N))).flow.SpaceTime)
    (h : (w.time : ℝ) - T ∈ (newPair L κ T N X₀ hX₀T hT o).times)
    (z : (newPair L κ T N X₀ hX₀T hT o).flow.SpaceTime)
    (hz : z = shiftLift L κ T N X₀ hX₀T hT o w h) : toOrig L κ T N X₀ hX₀T hT o z = w := by
  subst hz
  unfold toOrig shiftLift
  dsimp only
  erw [IsometryEquiv.apply_symm_apply]
  exact spaceTime_mk_sliceCongr _ _ _

/-- Relabelling the time of a row point keeps its point of `M`. -/
theorem sliceCongr_val (S : SmoothSeq n) (m : ℕ) {s t : limitTimes (S.T m)} (h : s = t)
    (p : (S.pair m).flow.Slice s) : (((S.pair m).flow.sliceCongr h p).val : S.M m) = p.val := by
  subst h
  rfl

/-- **The shift of a row point keeps its point of `M`.** -/
theorem shiftLift_some_val (j : ℕ)
    (w : (pairFamily L.toSmoothSeq Tinf L.limit (some (κ (j + N)))).flow.SpaceTime)
    (h : (w.time : ℝ) - T ∈ (newPair L κ T N X₀ hX₀T hT (some j)).times) :
    ((shiftLift L κ T N X₀ hX₀T hT (some j) w h).point.val : L.toSmoothSeq.M (κ (j + N))) =
      w.point.val := by
  have key : ∀ (s : (newPair L κ T N X₀ hX₀T hT (some j)).times)
      (y : (((pairFamily L.toSmoothSeq Tinf L.limit (some (κ (j + N)))).flow.parabolicRescale
        1 (-T)).restrict (newPair_times_subset L κ T N X₀ hX₀T hT (some j))).Slice s),
      ((((isos L κ T N X₀ hX₀T hT (some j)).slice s).symm y).val :
        L.toSmoothSeq.M (κ (j + N))) = y.val.val := by
    intro s y
    have e := rowIso_slice_val_val (rows L κ T N X₀ hT j)
      (newPair_times_subset L κ T N X₀ hX₀T hT (some j)) s
      (((isos L κ T N X₀ hX₀T hT (some j)).slice s).symm y)
    rw [← e]
    exact congrArg (fun z => (z.val.val : L.toSmoothSeq.M (κ (j + N))))
      (IsometryEquiv.apply_symm_apply ((isos L κ T N X₀ hX₀T hT (some j)).slice s) y)
  exact (key ⟨(w.time : ℝ) - T, h⟩ _).trans (sliceCongr_val L.toSmoothSeq (κ (j + N)) _ _)

/-- The shifted rows have points. -/
theorem nonempty_row (j : ℕ) : Nonempty (newPair L κ T N X₀ hX₀T hT (some j)).flow.SpaceTime := by
  obtain ⟨r, hr0, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.mp (rows L κ T N X₀ hT j).T_pos
  have hr : 0 < r := by
    rcases hr0.lt_or_eq with h | h
    · exact h
    · subst h
      simp at hr1
  let t : (newPair L κ T N X₀ hX₀T hT (some j)).times :=
    ⟨-r, show -r < 0 ∧ ENNReal.ofReal (-(-r)) < (rows L κ T N X₀ hT j).T from
      ⟨by linarith, by rwa [neg_neg]⟩⟩
  exact ⟨⟨t, ((newPair L κ T N X₀ hX₀T hT (some j)).nonempty_slice t).some⟩⟩

omit [NeZero n] in
theorem measurableSet_limitTimes (X : ℝ≥0∞) : MeasurableSet (limitTimes X) :=
  (measurableSet_lt measurable_id measurable_const).inter
    (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_neg) measurable_const)

end RicciFlow.Bamler.Structure.ShiftCorr

namespace RicciFlow.Bamler.Structure

open ShiftCorr SmoothSeq NoncollapsedRFLimit

/-- **`ShiftCorrTransferStatement`.** -/
theorem shiftCorrTransfer : ShiftCorrTransferStatement := by
  intro n _ Y₀ τ₀ Tinf L κ hκ T N X₀ hX₀T hT ψ hψ X hXT hXc
  classical
  have hS := newPair_times_subset L κ T N X₀ hX₀T hT
  -- the family along `(κ (· + N)) ∘ ψ`
  let Y : ∀ o : Option ℕ,
      (pairFamily L.toSmoothSeq Tinf L.limit ((o.map ψ).map fun k => κ (k + N))).flow.SpaceTime :=
    fun o => match o with
      | none => X none
      | some k => X (some k)
  have hY : ((L.C.reindex (Option.map fun k => κ (k + N))).reindex
      (Option.map ψ)).PointConvergesWithin (fun o => (Y o).time) (fun o => (Y o).point) ∅ := by
    have hf : (Option.map fun k => κ (ψ k + N)) =
        fun o : Option ℕ => (o.map ψ).map fun k => κ (k + N) :=
      funext fun o => by cases o <;> rfl
    have hx : HEq X Y := Function.hfunext rfl fun o o' ho => by
      cases ho
      cases o <;> rfl
    exact pointConvergesWithin_reindex_congr hf hx hXc
  have htend : Tendsto (fun k => ((X (some k)).time : ℝ)) atTop (𝓝 ((X none).time : ℝ)) :=
    ((pointConvergesWithin_iff _ _ _ _).1 hXc).1
  have hev : ∀ᶠ k in atTop, ((X (some k)).time : ℝ) < T := htend.eventually (eventually_lt_nhds hXT)
  have hmemk : ∀ k, ((X (some k)).time : ℝ) < T →
      ((X (some k)).time : ℝ) - T ∈ (newPair L κ T N X₀ hX₀T hT (some (ψ k))).times := by
    intro k hk
    refine ((rows L κ T N X₀ hT (ψ k)).mem_limitTimes_iff _).2 ?_
    change T + (((X (some k)).time : ℝ) - T) ∈ limitTimes (L.toSmoothSeq.T (κ (ψ k + N))) ∩ Iio T
    rw [add_sub_cancel]
    exact ⟨(X (some k)).time.2, hk⟩
  -- the shifted family
  let X' : ∀ o : Option ℕ, (newPair L κ T N X₀ hX₀T hT (o.map ψ)).flow.SpaceTime :=
    fun o => match o with
      | none => shiftMap L T X₀ hX₀T (X none)
      | some k => if h : ((X (some k)).time : ℝ) < T then
          shiftLift L κ T N X₀ hX₀T hT (some (ψ k)) (X (some k)) (hmemk k h)
        else (nonempty_row L κ T N X₀ hX₀T hT (ψ k)).some
  have hX'none : X' none = shiftLift L κ T N X₀ hX₀T hT none (X none)
      (shiftPoint L T X₀ hX₀T (X none) hXT).time.2 := by
    change shiftMap L T X₀ hX₀T (X none) = _
    unfold shiftMap
    rw [dite_eq_left hXT]
    rfl
  refine ⟨X', ?_, rfl, ?_⟩
  · have h0 : Y none = toOrig L κ T N X₀ hX₀T hT none (X' none) :=
      (toOrig_shiftLift L κ T N X₀ hX₀T hT none (X none) _ (X' none) hX'none).symm
    have he : ∀ᶠ k in atTop, Y (some k) = toOrig L κ T N X₀ hX₀T hT (some (ψ k)) (X' (some k)) := by
      filter_upwards [hev] with k hk
      exact (toOrig_shiftLift L κ T N X₀ hX₀T hT (some (ψ k)) (X (some k)) (hmemk k hk) _
        (dite_eq_left hk)).symm
    have hU := hY.congr_eventually
      (y := fun o => toOrig L κ T N X₀ hX₀T hT (o.map ψ) (X' o)) h0 he
    have hR := pointConvergesWithin_parabolicRescale _ 1 (-T)
      (fun o => (⟨⟨((X' o).time : ℝ), hS (o.map ψ) (X' o).time.2⟩,
        (isos L κ T N X₀ hX₀T hT (o.map ψ)).slice (X' o).time (X' o).point⟩ :
          ((pairFamily L.toSmoothSeq Tinf L.limit
            ((o.map ψ).map fun k => κ (k + N))).flow.parabolicRescale 1 (-T)).SpaceTime)) hU
    have hdown : ∀ o : Option ℕ, ∀ s ∈ limitTimes (Tinf - ENNReal.ofReal (-T)),
        s ∈ parabolicTimes (pairFamily L.toSmoothSeq Tinf L.limit
          ((o.map ψ).map fun k => κ (k + N))).times 1 (-T) →
        s ∈ (newPair L κ T N X₀ hX₀T hT (o.map ψ)).times := by
      rintro (_ | k) s hs hsI
      · refine ⟨hs, ?_⟩
        have h' := mem_parabolicTimes_one.1 hsI
        refine mem_parabolicTimes_one.2 ⟨h', ?_⟩
        change T + s < ((X₀ none).time : ℝ)
        rw [hX₀T]
        linarith [hs.1]
      · refine ((rows L κ T N X₀ hT (ψ k)).mem_limitTimes_iff s).2
          ⟨mem_parabolicTimes_one.1 hsI, ?_⟩
        change T + s < T
        linarith [hs.1]
    have hTr := pointConvergesWithin_truncate
      (((L.C.reindex (Option.map fun k => κ (k + N))).reindex (Option.map ψ)).parabolicRescale
        1 (-T))
      (fun o => (newPair L κ T N X₀ hX₀T hT (o.map ψ)).times) (fun o => hS (o.map ψ))
      (limitTimes_shift_subset (T_mem L T X₀ hX₀T)) (measurableSet_limitTimes _)
      (fun o => ⟨(X' o).time, (isos L κ T N X₀ hX₀T hT (o.map ψ)).slice (X' o).time (X' o).point⟩)
      hdown hR
    unfold corr
    rw [reindex_transportFlowIsometry, reindex_truncate, reindex_parabolicRescale]
    exact (pointConvergesWithin_transportFlowIsometry_iff _
      (fun o => isos L κ T N X₀ hX₀T hT (o.map ψ)) (fun o => (X' o).time)
      (fun o => (X' o).point) ∅).2 hTr
  · filter_upwards [hev] with k hk
    have hx : X' (some k) =
        shiftLift L κ T N X₀ hX₀T hT (some (ψ k)) (X (some k)) (hmemk k hk) := dite_eq_left hk
    rw [hx]
    exact ⟨rfl, shiftLift_some_val L κ T N X₀ hX₀T hT (ψ k) (X (some k)) (hmemk k hk)⟩

/-- **`NoncollapsedRFLimitShiftCorrespondenceStatement`**, with no children. -/
theorem noncollapsedRFLimitShiftCorrespondence : NoncollapsedRFLimitShiftCorrespondenceStatement :=
  noncollapsedRFLimitShiftCorrespondence_of_transfer shiftCorrTransfer

/-- **`NoncollapsedRFLimitShiftLimitStatement`**, with no children. -/
theorem noncollapsedRFLimitShiftLimit : NoncollapsedRFLimitShiftLimitStatement :=
  noncollapsedRFLimitShiftLimit_of_transfer shiftCorrTransfer

end RicciFlow.Bamler.Structure
