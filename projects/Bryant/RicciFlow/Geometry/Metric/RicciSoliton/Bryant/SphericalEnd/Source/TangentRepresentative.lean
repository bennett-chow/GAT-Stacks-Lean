/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.TangentConcentration
import RicciFlow.Bamler.MetricFlow.FutureCompletionOldContinuity

/-! # A fully defined future-continuous representative of the measured tangent

Bamler II, Remark 7.2 and Theorem 7.6 (journal numbering), provide the
completion and time-continuity constructions. Here the concentration and
variance hypotheses follow from the original sequence. The isometry retains
the singleton at zero as well as a conull set of actual negative slices.
-/
noncomputable section
open Set MeasureTheory ProbabilityTheory Bamler
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlowPair

/-- The singleton terminal slice of a concentrated pair controls its entire
backward variance, including at zero. -/
theorem variance_le_of_singleton_zero {H : ℝ≥0} {P : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hc : P.flow.IsHConcentrated H) (ht : P.HasSingletonSlice 0) (s : P.times) :
    P.conjugate.variance s ≤ ENNReal.ofReal ((H : ℝ) * -(s : ℝ)) := by
  obtain ⟨hz, hsing⟩ := ht
  let z : P.times := ⟨0, hz⟩
  obtain ⟨x⟩ := P.nonempty_slice z
  have hsz : s ≤ z := P.subset s.2
  have hv := hc s z hsz x x
  rw [P.conjugate.kernel_eq_probability_of_subsingleton s z hsz x, edist_self,
    zero_pow (by decide : 2 ≠ 0), zero_add] at hv
  simpa only [MetricFlow.ConjugateHeatFlow.variance, show (z : ℝ) = 0 from rfl, zero_sub] using hv

end Bamler.MetricFlowPair
namespace BryantBlueprint.PhysicalTangentSequence
open Bamler.MetricFlowPair Bamler.SmoothFlow
variable {S : ClosedFlowSource.{u}} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- The measured tangent has an almost-always isometric representative on the
whole closed past, with global future continuity, the true concentration
constant, and the absolute variance estimate at every time. The almost-always
isometry retains the actual terminal pole. -/
theorem exists_futureContinuous_tangent (R : PhysicalTangentSequence S Q) :
    ∃ (V : MetricFlowPair.{u} (Iic (0 : ℝ))) (e : Q.AEIsometry V),
      0 ∈ e.times ∧ V.times = Iic 0 ∧ V.HasSingletonSlice 0 ∧
      V.flow.IsHConcentrated (bamlerHn 4) ∧ V.flow.IsFutureContinuous ∧
      ∀ t : V.times, V.conjugate.variance t ≤ ENNReal.ofReal ((bamlerHn 4 : ℝ) * -(t : ℝ)) := by
  classical
  obtain ⟨G, hg, hn, hz, hc, _⟩ := R.exists_concentrated_conull_tangent
  let U := Q.conullRestrict hg hn
  have hI : (Iic (0 : ℝ)).OrdConnected := ordConnected_Iic
  have hTC : Iic (0 : ℝ) ⊆ rightLimitClosure U.times :=
    hI.subset_rightLimitClosure_of_conull_of_top_mem bddAbove_Iic hn (by rw [csSup_Iic]; exact hz)
  obtain ⟨V, hV, hcV, e, he⟩ :=
    U.exists_full_representative_on_rightLimit_subset hc (Subset.rfl : Iic (0 : ℝ) ⊆ Iic 0)
      hTC (by simp) (Subset.rfl : G ⊆ U.times) (hg.trans Q.subset)
  let e₁ := (Q.conullRestrictIsometry hg hn).trans e
  have hz₁ : 0 ∈ e₁.times := ⟨hz, he hz⟩
  have hVz : V.HasSingletonSlice 0 := (e₁.hasSingletonSlice_iff ⟨0, hz₁⟩).mp R.terminal
  let D (t : Iic (0 : ℝ)) := V.conjugate.meanDistance ⟨t, hV.symm.subset t.2⟩
  obtain ⟨W, hW, hcW, _, hfW, _, _, _, e₂, he₂⟩ :=
    V.exists_futureContinuous_representative_of_continuity_times hcV hI bddAbove_Iic hV
      (fun t => ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (variance_le_of_singleton_zero hcV hVz t)) D (fun _ => rfl)
  have hz₂ : 0 ∈ e₂.times := he₂ (Or.inr ⟨mem_Iic.mpr le_rfl, by simp⟩)
  let e₃ := e₁.trans e₂
  have hz₃ : 0 ∈ e₃.times := ⟨hz₁, hz₂⟩
  have hWz : W.HasSingletonSlice 0 := (e₃.hasSingletonSlice_iff ⟨0, hz₃⟩).mp R.terminal
  exact ⟨W, e₃, hz₃, hW, hWz, hcW, hfW, variance_le_of_singleton_zero hcW hWz⟩

end BryantBlueprint.PhysicalTangentSequence
