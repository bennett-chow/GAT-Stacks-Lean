/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.BadRowSlabSetting
import RicciFlow.Bamler.MetricFlow.ConvergenceChartAtlas
import RicciFlow.Bamler.MetricFlow.ParabolicLimitTheorem924

/-! # Applying Theorems 9.21 and 9.24 to a bad-row slab limit on an open window

The remaining inputs of `thm921_atlas_of_setting` and `thm924` for the restricted
tail setting of `BadRowSlabSettingStatement`:

* `badRowTail_restrict_nontrivial`: the restricted time domains are nontrivial;
* `badRowTail_restrict_htop`: every limit point of the window lies strictly below a
  later window time, which is `thm924`'s `htop`.

Two `example`s check that both theorems then apply.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Topology ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {n : ℕ} {Y : ℝ}
  {X : ℕ → CodimTwoBadRowGen.{u} E n Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- In a restricted tail setting the time domains are nontrivial. -/
theorem badRowTail_restrict_nontrivial {a : ℝ} (ha : a < 0) {M : ℕ}
    (hlt : ∀ k, (X (φ (k + M))).shiftStart < a) {A J : Set ℝ} {H : ℝ≥0}
    {C' : MetricFlow.Correspondence.{u, u}
      (fun o => ((badRowTail X φ R M o).restrict (inter_subset_left : _ ∩ Ioo a 0 ⊆ _)).flow) A}
    (hS : Setting (fun o => (badRowTail X φ R M o).restrict (inter_subset_left : _ ∩ Ioo a 0 ⊆ _))
      C' J H) (o : Option ℕ) :
    ((badRowTail X φ R M o).restrict (inter_subset_left : _ ∩ Ioo a 0 ⊆ _)).times.Nontrivial := by
  refine hS.nontrivial_times o ⟨a / 2, hS.fullyDefined o ⟨?_, by linarith, by linarith⟩⟩
  cases o with
  | none => exact show a / 2 ≤ 0 by linarith
  | some k =>
    exact show (X (φ (k + M))).shiftStart ≤ a / 2 ∧ a / 2 ≤ 0 from
      ⟨by linarith [hlt k], by linarith⟩

/-- **`htop` on the window**: every limit point of the restricted tail lies strictly below a
later time of the window. -/
theorem badRowTail_restrict_htop {a : ℝ} {M : ℕ}
    (x : ((badRowTail X φ R M none).restrict
      (inter_subset_left : _ ∩ Ioo a 0 ⊆ _)).flow.SpaceTime) :
    ∃ s ∈ Iic (0 : ℝ) ∩ Ioo a 0, (x.time : ℝ) < s := by
  have h1 : a < (x.time : ℝ) := x.time.2.1.2.1
  have h2 : (x.time : ℝ) < 0 := x.time.2.1.2.2
  exact ⟨(x.time : ℝ) / 2, ⟨show (x.time : ℝ) / 2 ≤ 0 by linarith, by linarith, by linarith⟩,
    by linarith⟩

/-- `thm921_atlas_of_setting` applies to a restricted tail setting. -/
example {a : ℝ} (ha : a < 0) {M : ℕ} (hlt : ∀ k, (X (φ (k + M))).shiftStart < a)
    {A J : Set ℝ} {H : ℝ≥0}
    {C' : MetricFlow.Correspondence.{u, u}
      (fun o => ((badRowTail X φ R M o).restrict (inter_subset_left : _ ∩ Ioo a 0 ⊆ _)).flow) A}
    (hS : Setting (fun o => (badRowTail X φ R M o).restrict (inter_subset_left : _ ∩ Ioo a 0 ⊆ _))
      C' J H) : True := by
  have _h := thm921_atlas_of_setting hS (fun o => hS.ordConnected_times o)
    (badRowTail_restrict_nontrivial ha hlt hS) hS.regularPartsCompatible'
  trivial

/-- `thm924` applies to a restricted tail setting, with `htop` from the window. Any proofs
`hI`, `hIn`, `hcompat` may be used; `badRowTail_restrict_nontrivial` supplies `hIn`. -/
example {a : ℝ} {M : ℕ} {A J : Set ℝ} {H : ℝ≥0}
    {C' : MetricFlow.Correspondence.{u, u}
      (fun o => ((badRowTail X φ R M o).restrict (inter_subset_left : _ ∩ Ioo a 0 ⊆ _)).flow) A}
    (hS : Setting (fun o => (badRowTail X φ R M o).restrict (inter_subset_left : _ ∩ Ioo a 0 ⊆ _))
      C' J H)
    (hI : ∀ o, ((badRowTail X φ R M o).restrict
      (inter_subset_left : _ ∩ Ioo a 0 ⊆ _)).times.OrdConnected)
    (hIn : ∀ o, ((badRowTail X φ R M o).restrict
      (inter_subset_left : _ ∩ Ioo a 0 ⊆ _)).times.Nontrivial)
    (hcompat : RegularPartsCompatible (fun o => (badRowTail X φ R M o).restrict
      (inter_subset_left : _ ∩ Ioo a 0 ⊆ _)))
    (xInf : ((badRowTail X φ R M none).restrict
      (inter_subset_left : _ ∩ Ioo a 0 ⊆ _)).flow.SpaceTime)
    (xs : ∀ k, ((badRowTail X φ R M (some k)).restrict
      (inter_subset_left : _ ∩ Ioo a 0 ⊆ _)).flow.SpaceTime)
    (hconv : C'.PointConvergesWithin
      (fun o => (extend (P := fun o => (badRowTail X φ R M o).restrict
        (inter_subset_left : _ ∩ Ioo a 0 ⊆ _)) xInf xs o).time)
      (fun o => (extend (P := fun o => (badRowTail X φ R M o).restrict
        (inter_subset_left : _ ∩ Ioo a 0 ⊆ _)) xInf xs o).point) J)
    (D Tm Tp Cc c : ℝ) (hD : 0 < D) (hTm : 0 < Tm) (hTp : 0 < Tp) (hc : 0 < c)
    (hP : ∀ᶠ k in atTop, ∃ h : xs k ∈ ((badRowTail X φ R M (some k)).restrict
        (inter_subset_left : _ ∩ Ioo a 0 ⊆ _)).flow.regularPart,
      (regularSpacetime hI hIn hcompat (some k)).IsOpenUnscathed ⟨xs k, h⟩ D Tm Tp ∧
      (regularSpacetime hI hIn hcompat (some k)).RmBoundedOn
        ((regularSpacetime hI hIn hcompat (some k)).openParabolicNbhd ⟨xs k, h⟩ D Tm Tp) Cc ∧
      ENNReal.ofReal c ≤ regularBallVolume hI hIn hcompat (some k) (xs k) D) :
    xInf ∈ smoothSet C' J hI hIn hcompat :=
  (thm924 hS hI hIn hcompat xInf xs hconv (badRowTail_restrict_htop xInf)
    D Tm Tp Cc c hD hTm hTp hc hP).1

end RicciFlow.Bamler.Structure
