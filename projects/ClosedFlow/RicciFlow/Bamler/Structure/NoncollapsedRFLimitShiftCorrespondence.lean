/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitShiftCorrespondenceCore

/-! # The shifted correspondence and the transfer, over two children

Bamler III, arXiv:2009.03243v2, `subsec_setup_limit` (l.4471–4480), `Thm_more_general_F_limit`
(l.666–671); Bamler II, arXiv:2003.07708v2, Definition 6.22.

`noncollapsedRFLimitShiftCorrespondence_of_children` proves
`NoncollapsedRFLimitShiftCorrespondenceStatement` (`NoncollapsedRFLimitShiftLimit.lean`) with the
correspondence `ShiftCorr.corr`, `J' = ∅` and the shift map `ShiftCorr.shiftMap`
(`NoncollapsedRFLimitShiftCorrespondenceCore.lean`), over two children about these objects.

* `ShiftCorrCompactsStatement`: the shifted pairs converge within `ShiftCorr.corr` on compacts.
* `ShiftCorrTransferStatement`: families converging within `𝔉 ∘ κ (ψ · + N)` to a point before
  `T` are transferred to families converging within `ShiftCorr.corr ∘ ψ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.Correspondence
open scoped NNReal ENNReal Topology

namespace RicciFlow.Bamler.Structure

open ShiftCorr

/-- **Child: convergence on compacts.** Given the convergence of the pole kernels on the past of
`T` within `𝔉 ∘ κ (· + N)`, the shifted pairs converge to the shifted pair of the past within
`ShiftCorr.corr` on every compact interval, with `J' = ∅`.

*Why true.* On `[a, b] ⊆ (-(T_∞ - |T|), 0)`, the distance within `ShiftCorr.corr` is the distance
within the rescaled and truncated `𝔉 ∘ κ (· + N)` of the pushed pole kernels
(`fDistanceWithin_restrictTime_transportFlowIsometry`); those are the rescaled backward kernels of
the poles, and the truncation sets and ambient set agree as sets with the rescaled ones of the
hypothesis on `[a + T, b + T]` (`fDistanceWithin_truncate_congr`), whose rescaled distance is the
original one (`fDistanceWithin_rescale_truncate`). `[a, b]` lies eventually in the row domains
because `T_i → T_∞`, and there are no missing ambient times. -/
def ShiftCorrCompactsStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (κ : ℕ → ℕ), StrictMono κ → ∀ (T : ℝ) (N : ℕ)
    (X₀ : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).flow.SpaceTime)
    (hX₀T : ((X₀ none).time : ℝ) = T), (∀ m, N ≤ m → ((X₀ (some m)).time : ℝ) = T) →
    ∀ hT : ∀ k, T ∈ limitTimes (L.toSmoothSeq.T (κ (k + N))),
    (∀ a b : ℝ, Icc a b ⊆ limitTimes Tinf →
      Tendsto (fun k => (((L.C.reindex (Option.map fun k => κ (k + N))).truncate
          (fun o => (pairFamily L.toSmoothSeq Tinf L.limit (o.map fun k => κ (k + N))).times ∩
            Iio ((X₀ (o.map fun k => κ (k + N))).time : ℝ))
          (fun _ => inter_subset_left)
          (inter_subset_left : limitTimes Tinf ∩ (L.limit.times ∩ Iio ((X₀ none).time : ℝ)) ⊆
            limitTimes Tinf)).restrictTime
          (inter_subset_left : (limitTimes Tinf ∩ (L.limit.times ∩ Iio ((X₀ none).time : ℝ))) ∩
            Icc a b ⊆ limitTimes Tinf ∩ (L.limit.times ∩ Iio ((X₀ none).time : ℝ)))).fDistanceWithin
          (some k) none
          ((pairFamily L.toSmoothSeq Tinf L.limit (some (κ (k + N)))).flow.kernelFlowFrom
            (X₀ (some (κ (k + N)))).time (X₀ (some (κ (k + N)))).point inter_subset_left
            fun _ hs => hs.2.le)
          (L.limit.flow.kernelFlowFrom (X₀ none).time (X₀ none).point inter_subset_left
            fun _ hs => hs.2.le) ∅) atTop (𝓝 0)) →
    ConvergesWithinOnCompacts (newPair L κ T N X₀ hX₀T hT) (corr L κ T N X₀ hX₀T hT) ∅

/-- **Child: the transfer.** A family converging within `𝔉 ∘ κ (ψ · + N)` to a point before
`T` has a family converging within `ShiftCorr.corr ∘ ψ` to its shift, eventually at the same points
of `M` and at the times shifted by `-T`.

*Why true.* The row times are eventually below `T`; there the shifted points are points of the
shifted rows, with the same points of `M`, and the finitely many other row points are arbitrary.
Transport along `ShiftCorr.isos` keeps point convergence
(`pointConvergesWithin_transportFlowIsometry_iff`), and the images are the rescaled points; the
rescaling at scale `1` carries kernels, embeddings, `W₁` distances and exceptional sets to the
shifted ones, and the truncation removes only times after the terminal times. -/
def ShiftCorrTransferStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (κ : ℕ → ℕ), StrictMono κ → ∀ (T : ℝ) (N : ℕ)
    (X₀ : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).flow.SpaceTime)
    (hX₀T : ((X₀ none).time : ℝ) = T)
    (hT : ∀ k, T ∈ limitTimes (L.toSmoothSeq.T (κ (k + N)))),
    ∀ ψ : ℕ → ℕ, StrictMono ψ →
    ∀ X : ∀ o : Option ℕ,
        (pairFamily L.toSmoothSeq Tinf L.limit (o.map fun k => κ (ψ k + N))).flow.SpaceTime,
      ((X none).time : ℝ) < T →
      (L.C.reindex (Option.map fun k => κ (ψ k + N))).PointConvergesWithin
        (fun o => (X o).time) (fun o => (X o).point) ∅ →
      ∃ X' : ∀ o : Option ℕ, (newPair L κ T N X₀ hX₀T hT (o.map ψ)).flow.SpaceTime,
        ((corr L κ T N X₀ hX₀T hT).reindex (Option.map ψ)).PointConvergesWithin
          (fun o => (X' o).time) (fun o => (X' o).point) ∅ ∧
        X' none = shiftMap L T X₀ hX₀T (X none) ∧
        ∀ᶠ k in atTop, ((X' (some k)).time : ℝ) = ((X (some k)).time : ℝ) - T ∧
          ((X' (some k)).point.val : L.toSmoothSeq.M (κ (ψ k + N))) =
            (X (some k)).point.val

/-- **`NoncollapsedRFLimitShiftCorrespondenceStatement` over the two children**, with
`𝔉' = ShiftCorr.corr`, `J' = ∅` and `ι = ShiftCorr.shiftMap`. -/
theorem noncollapsedRFLimitShiftCorrespondence_of_children
    (hcomp : ShiftCorrCompactsStatement) (htr : ShiftCorrTransferStatement) :
    NoncollapsedRFLimitShiftCorrespondenceStatement := by
  intro n _ Y₀ τ₀ Tinf L κ hκ T N X₀ _ hX₀T hNt hT hkern
  exact ⟨corr L κ T N X₀ hX₀T hT, ∅, hcomp L κ hκ T N X₀ hX₀T hNt hT hkern,
    shiftMap L T X₀ hX₀T, fun ψ hψ X hX hXc => htr L κ hκ T N X₀ hX₀T hT ψ hψ X hX hXc⟩

end RicciFlow.Bamler.Structure
