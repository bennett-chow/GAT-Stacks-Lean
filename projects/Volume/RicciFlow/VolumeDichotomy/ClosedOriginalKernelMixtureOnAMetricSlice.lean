/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedEveryConjugateLawFromOrdinaryChartDensities
import RicciFlow.VolumeDichotomy.ClosedOriginalKernelJointMeasurability
import RicciFlow.Bamler.MetricFlow.ConjugateEvolution

/-! # An arbitrary terminal probability on an earlier physical chart -/
noncomputable section
open Set Function MeasureTheory Bamler Bamler.MetricFlow
open scoped ENNReal Topology
namespace RicciFlow.VolumeDichotomy

/-- Average each actual later-pole density against the given terminal law. The
result represents the original backward evolution at the prescribed slice. -/
theorem original_terminal_probability_density_on_metric_chart
    {I : Set ℝ} (F : MetricFlow I) (ord : I.OrdConnected) (past : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (s t : I) (prior : s < t) (m : ProbabilityMeasure (F.Slice t))
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (j : Y → F.Slice s) (cj : Continuous j) (mj : MeasurableEmbedding j)
    (ν : Measure Y) [SFinite ν] :
    let k (p : F.Slice t) (y : Y) := F.regularPartHeatKernel ⟨t,p⟩ ⟨s,j y⟩
    (∀ p, (F.kernel s t prior.le p).comap j = ν.withDensity (fun y => ENNReal.ofReal (k p y))) →
      (∀ᵐ y ∂ν, Integrable (fun p => k p y) m.toMeasure) ∧
      (m.toMeasure.bind (F.kernel s t prior.le)).comap j =
        ν.withDensity (fun y => ENNReal.ofReal (∫ p, k p y ∂m.toMeasure)) := by
  intro k density
  let J := I ∩ Iic (t : ℝ)
  let B := F.restrict (inter_subset_left : J ⊆ I)
  let e : J := ⟨t,t.2,mem_Iic.mpr (le_refl (t : ℝ))⟩
  let a : J := ⟨s,s.2,mem_Iic.mpr prior.le⟩
  let law := B.conjugateHeatFlowOfTerminal e (fun r => r.2.2) m
  have ins (q : I) : Continuous (fun p : F.Slice q => (⟨q,p⟩ : F.SpaceTime)) :=
    F.continuous_sliceInclusion q (isLeftAccumulationTime_of_leftOpen ord past q.2)
  have joint : Measurable (uncurry k) := measurable_original_two_point_heat_kernel F ord past
    (fun z : F.Slice t × Y => ⟨t,z.1⟩) (fun z => ⟨s,j z.2⟩)
    ((ins t).comp continuous_fst) ((ins s).comp (cj.comp continuous_snd))
  have pos (p : F.Slice t) (y : Y) : 0 ≤ k p y := by
    by_cases reg : (⟨s,j y⟩ : F.SpaceTime) ∈ F.regularPart
    · exact regularPartHeatKernel_nonneg ord past reg prior
    · exact (regularPartHeatKernel_of_not_mem (F := F) (x := ⟨t,p⟩) (y := ⟨s,j y⟩)
        (fun h => reg h.1)).ge
  have result := conjugate_law_on_chart_from_ordinary_later_poles B law a e prior.le
    j mj ν k joint pos density
  have terminal : law.probability e = m := B.conjugateHeatFlowOfTerminal_terminal e _ m
  dsimp only at result
  rw [terminal] at result
  exact result

end RicciFlow.VolumeDichotomy
