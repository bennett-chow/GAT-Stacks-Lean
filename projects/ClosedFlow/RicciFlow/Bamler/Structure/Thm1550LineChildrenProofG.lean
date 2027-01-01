/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550LineChildrenProofF

/-! # Theorem 15.50 (v) line children: measurability of the cutoff weights on a slice

Bamler III, arXiv:2009.03243v2, proof of Theorem 15.50 (v), with Lemma 15.27(b3)
(`Lem_eta_r_on_RR`, TeX line 4952). This file proves the child
`Thm1550LineCutWeightMeasurableStatement` (`Thm1550LineChildrenProofF.lean`), hence
`Thm1550LineSliceIntegrandMeasurableStatement` (`Thm1550LineChildrenProofB.lean`):

* `elc1550G_measurable_cutWeight`: a function on `ℛ` that is smooth in the charts of the
  regular-part spacetime (`IsSmoothWithGradientTimeBounds`), extended by `0`, is Borel on each
  slice: it is continuous on the open regular slice (`isOpen_regularSlice`; the chart slice maps
  are open embeddings) and `0` off it.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **A chart-smooth weight on `ℛ`, extended by `0`, is measurable on a slice.** -/
theorem elc1550G_measurable_cutWeight {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (hIn : I.Nontrivial)
    (hcompat : ∀ c₁ c₂ : F.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    (f : F.regularPart → ℝ) {Cx Ct : ℝ}
    (hf : IsSmoothWithGradientTimeBounds (thm1560Spacetime F hI hIn hcompat) f Cx Ct) (s : I) :
    Measurable (fun y : F.Slice s => elc1550CutWeight F f ⟨s, y⟩) := by
  classical
  have hU : IsOpen (regularSlice F s) := isOpen_regularSlice hI hIl s
  obtain ⟨s, hsI⟩ := s
  have hcont : ContinuousOn (fun y : F.Slice ⟨s, hsI⟩ => elc1550CutWeight F f ⟨⟨s, hsI⟩, y⟩)
      (regularSlice F ⟨s, hsI⟩) := by
    intro y hy
    refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨φ, hφ, ⟨q, ⟨t', ht'⟩⟩, hq⟩ := hy
    have hts : t' = s := congrArg (fun z : F.SpaceTime => (z.time : ℝ)) hq
    subst hts
    have hacc : IsLeftAccumulationTime I t' := isLeftAccumulationTime_of_leftOpen hI hIl hsI
    have hemb := φ.isOpenEmbedding_slice_of_leftAccumulation ⟨t', ht'⟩ hacc
    have hyq : φ.slice ⟨t', ht'⟩ q = y := (φ.eq_slice_of_toSpaceTime_eq (t := ⟨_, ht'⟩) hq).2
    rw [← hyq, ← hemb.continuousAt_iff]
    have hsO : t' ∈ φ.openTimes := ⟨ht', hφ⟩
    obtain ⟨w, W, hW, hwW, hweq⟩ := (hf φ.toRegularPartChart ⟨φ, rfl⟩ (q, ⟨t', hsO⟩)).1
    have hpair : Continuous (fun p : φ.Carrier => (p, t')) := continuous_id.prodMk continuous_const
    have hW' : W ∈ 𝓝 (q, t') := hW
    have hwc : ContinuousAt w (q, t') := hwW.continuousOn.continuousAt hW'
    have hc : ContinuousAt (fun p : φ.Carrier => w (p, t')) q :=
      hwc.comp (f := fun p : φ.Carrier => (p, t')) hpair.continuousAt
    refine hc.congr ?_
    have hev : ∀ᶠ p in 𝓝 q, (p, t') ∈ W :=
      hpair.continuousAt.preimage_mem_nhds (f := fun p : φ.Carrier => (p, t')) hW'
    filter_upwards [hev] with p hp
    have h1 := hweq (p, ⟨t', hsO⟩) hp
    have hreg : (⟨⟨t', hsI⟩, φ.slice ⟨t', ht'⟩ p⟩ : F.SpaceTime) ∈ F.regularPart :=
      ⟨φ, hφ, (p, ⟨t', ht'⟩), rfl⟩
    simp only [Function.comp, elc1550CutWeight, dite_eq_left hreg]
    rw [h1]
    exact congrArg f (Subtype.ext rfl)
  have heq : (fun y : F.Slice ⟨s, hsI⟩ => elc1550CutWeight F f ⟨⟨s, hsI⟩, y⟩) =
      (regularSlice F ⟨s, hsI⟩).piecewise
        (fun y => elc1550CutWeight F f ⟨⟨s, hsI⟩, y⟩) (fun _ => 0) := by
    funext y
    by_cases hy : y ∈ regularSlice F ⟨s, hsI⟩
    · rw [Set.piecewise_eq_of_mem _ _ _ hy]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hy]
      have hy' : (⟨⟨s, hsI⟩, y⟩ : F.SpaceTime) ∉ F.regularPart := hy
      simp only [elc1550CutWeight, dite_eq_right hy']
  rw [heq]
  exact hcont.measurable_piecewise continuousOn_const hU.measurableSet

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The cutoff weights are measurable on the slices** (proved). -/
theorem thm1550LineCutWeightMeasurable_proved (k : ℕ) :
    Thm1550LineCutWeightMeasurableStatement.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess htime
    htie hker hI' hIn' hcompat' C₀ Rad η hcd t hat ht0 z hz s hs has hst r hr
  have hI0 : R.times = Iic 0 := hZ.2.1
  have hIl : ∀ s ∈ R.times, ∃ s' ∈ R.times, s' < s := by
    intro s hs
    rw [hI0] at hs ⊢
    exact ⟨s - 1, mem_Iic.2 (by linarith [mem_Iic.1 hs]), by linarith⟩
  exact (elc1550G_measurable_cutWeight hI' hIl hIn' hcompat' (η r)
    (hcd.2.2 r hr).2.2.2.1 s).aemeasurable

/-- **`Thm1550LineSliceIntegrandMeasurableStatement`** (proved). -/
theorem thm1550LineSliceIntegrandMeasurable_proved (k : ℕ) :
    Thm1550LineSliceIntegrandMeasurableStatement.{u} E k :=
  thm1550LineSliceIntegrandMeasurable_of_cutWeight (thm1550LineCutWeightMeasurable_proved k)

end RicciFlow.Bamler.Structure
