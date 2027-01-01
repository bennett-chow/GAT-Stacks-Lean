/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentSourceApproximation
import RicciFlow.Bamler.MetricFlow.PairConvergenceRealizationCompact

/-! A prescribed actual pole in an ancient closed-source limit is itself the
limit of actual closed-source based pasts. Source poles and a single native
complete comparison are constructed, using journal6.22 and6.6. No pointed
source approximation or convergence of based pasts is an input. -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal
universe u v
namespace RicciFlow.VolumeDichotomy

/-- Actual point-kernel source families, with their precise ambient pasts. -/
def fixedBasedPastFamily
    {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {b : ℝ}
    (hb : ∀ o, b ∈ (P o).times) (xs : ∀ o, (P o).flow.Slice ⟨b, hb o⟩) :
    ∀ o, MetricFlowPair.{u} (I o ∩ Iic b) :=
  fun o => (P o).pointedPast ⟨b, hb o⟩ (xs o)

/-- Genuine native based-past approximation at an arbitrary prescribed
interior pole of a fully ancient ambient limit. -/
theorem exists_fixedBasedPastFamily_convergence
    {I : Option ℕ → Set ℝ} {A J : Set ℝ} {h : ℝ}
    (P : ∀ o, MetricFlowPair.{u} (I o))
    (C : Correspondence.{u, v} (fun o => (P o).flow) A)
    (hn : ConvergesWithinOnCompacts P C J) (hlim : I none = Iic h) {H : ℝ≥0}
    (hH : ∀ o, (P o).flow.IsHConcentrated H) {b : ℝ}
    (hb : ∀ o, b ∈ (P o).times) (z : (P none).flow.Slice ⟨b, hb none⟩) :
    ∃ xs : ∀ o, (P o).flow.Slice ⟨b, hb o⟩, xs none = z ∧
      C.PointConvergesWithinIn (fun o => ⟨b, hb o⟩) xs J (I none ∩ Iio b) ∧
      ∃ D : Correspondence.{u,u} (fun o => (fixedBasedPastFamily P hb xs o).flow)
          (I none ∩ Iic b),
        (∀ s, CompleteSpace (D.Space s)) ∧ (∀ s, SeparableSpace (D.Space s)) ∧
        D.times none = (fixedBasedPastFamily P hb xs none).times ∧
        ConvergesWithinOnCompacts (fixedBasedPastFamily P hb xs) D ∅ := by
  have hI : (I none).OrdConnected := hlim.symm ▸ ordConnected_Iic
  obtain ⟨xs,hxs,hpoint,hpast⟩ := hn.exists_tendsto_fDistance_pointedPast hI hH hb z
  subst hxs
  refine ⟨xs,rfl,hpoint,?_⟩
  apply exists_convergesWithinOnCompacts (fixedBasedPastFamily P hb xs)
    (hI.inter ordConnected_Iic) ∅
  intro a d had ε hε
  let a' := min a (b-1)
  have ha'b : a' < b := (min_le_right a (b-1)).trans_lt (by linarith)
  have hb' : b ≤ h := by
    have hh := (P none).subset (hb none)
    rwa [hlim] at hh
  have hwindow : Icc a' b ⊆ I none := by
    rw [hlim]
    exact fun _ ht => ht.2.trans hb'
  have hsub : Icc a d ⊆ Icc a' b := by
    intro s hs
    exact ⟨(min_le_left _ _).trans hs.1,(had hs).2⟩
  filter_upwards [hpast a' ha'b hwindow ε hε] with n hn'
  obtain ⟨hnwin,hndist⟩ := hn'
  refine ⟨hsub.trans hnwin, ?_⟩
  have hd := fDistance_restrict_le_of_subset
    ((P (some n)).pointedPast ⟨b, hb (some n)⟩ (xs (some n)))
    ((P none).pointedPast ⟨b, hb none⟩ (xs none)) hnwin
    (fun _ ht => ⟨hwindow ht,ht.2⟩) hsub measurableSet_Icc ∅
  simpa only [fixedBasedPastFamily, empty_inter] using hd.trans_lt hndist

end RicciFlow.VolumeDichotomy
