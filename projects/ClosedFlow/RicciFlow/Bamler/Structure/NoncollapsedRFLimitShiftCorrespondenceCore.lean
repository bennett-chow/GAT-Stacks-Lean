/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitShiftCorrespondenceIso

/-! # The shifted correspondence and the shift map

Bamler III, arXiv:2009.03243v2, `subsec_setup_limit` (l.4471–4480).

In the setting of `NoncollapsedRFLimitShiftCorrespondenceStatement`:

* `ShiftCorr.corr`: `𝔉 ∘ κ (· + N)`, shifted by `-T` (`Correspondence.parabolicRescale` at
  scale `1`), truncated at the times of the shifted pairs over `(-(T_∞ - |T|), 0)`, and
  transported along the slice identifications `ShiftCorr.isos` (`rowIso`, `shiftLimitIso`);
* `ShiftCorr.shiftMap`: the shift `ι` of the points of `𝒳` before `T` (junk elsewhere).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.Correspondence
open scoped NNReal ENNReal Topology

namespace RicciFlow.Bamler.Structure.ShiftCorr

open SmoothSeq NoncollapsedRFLimit

/-- **The shift into the shifted limit times**: a time `u ∈ (-T_∞, 0)` before `T` gives
`u - T ∈ (-(T_∞ - |T|), 0)`. -/
theorem sub_mem_limitTimes_shift {Tinf : ℝ≥0∞} {T u : ℝ} (hT : T ∈ limitTimes Tinf)
    (hu : u ∈ limitTimes Tinf) (huT : u < T) :
    u - T ∈ limitTimes (Tinf - ENNReal.ofReal (-T)) := by
  have he : ENNReal.ofReal (-u) = ENNReal.ofReal (-(u - T)) + ENNReal.ofReal (-T) := by
    rw [← ENNReal.ofReal_add (by linarith) (by linarith [hT.1])]
    ring_nf
  refine ⟨by linarith, ?_⟩
  have h2 := hu.2
  rw [he] at h2
  exact lt_tsub_iff_right.2 h2

/-- The shifted limit times lie in the rescaled limit times. -/
theorem limitTimes_shift_subset {Tinf : ℝ≥0∞} {T : ℝ} (hT : T ∈ limitTimes Tinf) :
    limitTimes (Tinf - ENNReal.ofReal (-T)) ⊆ parabolicTimes (limitTimes Tinf) 1 (-T) :=
  fun s hs => by
    change (s - -T) / ((1 : ℝ≥0) : ℝ) ^ 2 ∈ limitTimes Tinf
    rw [preTime_one]
    exact (mem_limitTimes_shift hT hs).1

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
  (κ : ℕ → ℕ) (T : ℝ) (N : ℕ)
  (X₀ : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).flow.SpaceTime)
  (hX₀T : ((X₀ none).time : ℝ) = T)
  (hT : ∀ k, T ∈ limitTimes (L.toSmoothSeq.T (κ (k + N))))

/-- The shifted pole rows. -/
abbrev rows : ℕ → L.toSmoothSeq.ShiftRow :=
  L.shiftPoleRow κ N T hT fun k => (X₀ (some (κ (k + N)))).point.val

/-- The shifted family: the shifted pole rows and the shifted pair of the past of `x₁`. -/
abbrev newPair :
    ∀ o : Option ℕ, MetricFlowPair.{0}
      (o.elim (limitTimes (Tinf - ENNReal.ofReal (-T)))
        fun i => limitTimes ((L.toSmoothSeq.shiftRows (rows L κ T N X₀ hT)).T i)) :=
  pairFamily (L.toSmoothSeq.shiftRows (rows L κ T N X₀ hT)) (Tinf - ENNReal.ofReal (-T))
    (L.shiftPastPair T (X₀ none).time hX₀T (X₀ none).point)

include hX₀T in
/-- The time `T` is a limit time. -/
theorem T_mem : T ∈ limitTimes Tinf := hX₀T ▸ L.limit.subset (X₀ none).time.2

/-- The times of the shifted family lie in the rescaled times of `𝔉 ∘ κ (· + N)`. -/
theorem newPair_times_subset : ∀ o : Option ℕ,
    (newPair L κ T N X₀ hX₀T hT o).times ⊆
      parabolicTimes (pairFamily L.toSmoothSeq Tinf L.limit
        (o.map fun k => κ (k + N))).times 1 (-T)
  | none => L.shiftPastPair_times_subset T _ hX₀T _
  | some k => limitTimes_subset_parabolic (rows L κ T N X₀ hT k)

/-- The slice identifications of the shifted family with the restricted rescaled family. -/
def isos : ∀ o : Option ℕ, FlowIsometry (newPair L κ T N X₀ hX₀T hT o).flow
    (((pairFamily L.toSmoothSeq Tinf L.limit (o.map fun k => κ (k + N))).flow.parabolicRescale
      1 (-T)).restrict (newPair_times_subset L κ T N X₀ hX₀T hT o))
  | none => L.shiftLimitIso T _ hX₀T _
  | some k => rowIso (rows L κ T N X₀ hT k) (newPair_times_subset L κ T N X₀ hX₀T hT (some k))

/-- The rescaling of `𝔉 ∘ κ (· + N)` by the shift `-T`. -/
abbrev rescaled := (L.C.reindex (Option.map fun k => κ (k + N))).parabolicRescale 1 (-T)

/-- **The shifted correspondence** `𝔉'`. -/
def corr : Correspondence.{0, 0} (fun o => (newPair L κ T N X₀ hX₀T hT o).flow)
    (limitTimes (Tinf - ENNReal.ofReal (-T))) :=
  ((rescaled L κ T N).truncate (fun o => (newPair L κ T N X₀ hX₀T hT o).times)
    (newPair_times_subset L κ T N X₀ hX₀T hT)
    (limitTimes_shift_subset (T_mem L T X₀ hX₀T))).transportFlowIsometry
    (isos L κ T N X₀ hX₀T hT)

/-- A point of `𝒳` before `T`, shifted to the shifted pair of the past. -/
def shiftPoint (w : L.flow.SpaceTime) (hw : (w.time : ℝ) < T) :
    (L.shiftPastPair T (X₀ none).time hX₀T (X₀ none).point).flow.SpaceTime :=
  let s : (L.shiftPastPair T (X₀ none).time hX₀T (X₀ none).point).times :=
    ⟨(w.time : ℝ) - T, sub_mem_limitTimes_shift (T_mem L T X₀ hX₀T)
      (L.limit.subset w.time.2) hw, by
        change ((w.time : ℝ) - T - -T) / ((1 : ℝ≥0) : ℝ) ^ 2 ∈ L.limit.times ∩ Iio _
        rw [preTime_one, add_sub_cancel, hX₀T]
        exact ⟨w.time.2, hw⟩⟩
  ⟨s, ((L.shiftLimitIso T _ hX₀T _).slice s).symm (ScaledMetric.mk (L.flow.sliceCongr
    (Subtype.ext (by
      change (w.time : ℝ) = ((w.time : ℝ) - T - -T) / ((1 : ℝ≥0) : ℝ) ^ 2
      rw [preTime_one, add_sub_cancel])) w.point))⟩

/-- The shifted pair of the past has points. -/
theorem nonempty_shift :
    Nonempty (L.shiftPastPair T (X₀ none).time hX₀T (X₀ none).point).flow.SpaceTime := by
  obtain ⟨T₁, hT₁, hlt⟩ := limitTimes_leftOpen Tinf T (T_mem L T X₀ hX₀T)
  exact ⟨shiftPoint L T X₀ hX₀T ⟨⟨T₁, L.fullyDefined hT₁⟩,
    (L.limit.nonempty_slice ⟨T₁, L.fullyDefined hT₁⟩).some⟩ hlt⟩

open Classical in
/-- **The shift map** `ι`: the shift before `T`, junk elsewhere. -/
def shiftMap (w : L.flow.SpaceTime) :
    (L.shiftPastPair T (X₀ none).time hX₀T (X₀ none).point).flow.SpaceTime :=
  if hw : (w.time : ℝ) < T then shiftPoint L T X₀ hX₀T w hw
  else (nonempty_shift L T X₀ hX₀T).some

end RicciFlow.Bamler.Structure.ShiftCorr
