/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RepresentativeSequence
import RicciFlow.Bamler.MetricFlow.ConjugateSupportPair

/-! # The support-pair convention of the original-sequence regularity theorems

The canonical representative is put on the literal time set `Iic 0`. Taking
the supports of its distinguished probabilities gives exactly the dependent
type of limit pair used in Bamler III. Each such support is the entire slice.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlowPair
variable {I : Set ℝ} (V : MetricFlowPair.{u} I) (h : I ⊆ V.times)

/-- Actual time relabeling of a pair defined at every ambient time. -/
private def totalPairIsometry :
    V.AEIsometry (ofConjugateHeatFlow (V.flow.restrict h) (V.conjugate.restrict V.flow h)
      (fun t => V.fullSupport ⟨t, h t.2⟩)) where
  times := I
  subset_left := h
  subset_right := Subset.rfl
  null_left := by simp [sdiff_eq_empty.mpr V.subset]
  null_right := by change volume (I \ I) = 0; simp
  iso :=
    { slice := fun _ => IsometryEquiv.refl _
      map_kernel := fun _ _ _ _ => Measure.map_id }
  map_probability _ := Measure.map_id

/-- Putting a fully defined pair on the supports of its probabilities retains
every time, all old transition kernels, and the actual distinguished measures. -/
def toFullSupportPairIsometry :
    V.AEIsometry (ofConjugateHeatFlowSupport (V.conjugate.restrict V.flow h)) :=
  (totalPairIsometry V h).trans
    (ofConjugateHeatFlowSupportAEIsometry (V.conjugate.restrict V.flow h)
      (fun t => V.fullSupport ⟨t, h t.2⟩)).symm

theorem toFullSupportPairIsometry_times :
    (toFullSupportPairIsometry V h).times = I := inter_self I

/-- The support restrictions of a full-support conjugate heat flow are
globally flow-isometric to the original flow, over the same time domain. -/
def fullSupportFlowIsometry {K : Set ℝ} {F : MetricFlow.{u} K} (μ : F.ConjugateHeatFlow)
    (hf : ∀ t, (μ.probability t : Measure (F.Slice t)).support = univ) :
    MetricFlow.FlowIsometry (ofConjugateHeatFlowSupport μ).flow F where
  slice t := ofConjugateHeatFlowSupportSliceIsometry μ t (hf t)
  map_kernel s t hst x := ofConjugateHeatFlowSupport_map_kernel μ s t hst x

end Bamler.MetricFlowPair
namespace BryantBlueprint.PhysicalTangentSequence
open Bamler.MetricFlowPair Bamler.SmoothFlow
variable {S : ClosedFlowSource.{u}} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- A measured limit in the exact support-pair convention of Bamler III,
physically realized with the original second poles and round slices on the
common conull set. All negative times belong to the new limit domain. -/
theorem exists_realized_support_limit (R : PhysicalTangentSequence S Q) :
    ∃ (F : MetricFlow.{u} (Iic (0 : ℝ))) (μ : F.ConjugateHeatFlow)
      (e : Q.AEIsometry (ofConjugateHeatFlowSupport μ)),
      0 ∈ e.times ∧ Nonempty (PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)) ∧
      (ofConjugateHeatFlowSupport μ).HasSingletonSlice 0 ∧
      (ofConjugateHeatFlowSupport μ).flow.IsHConcentrated (bamlerHn 4) ∧
      (ofConjugateHeatFlowSupport μ).flow.IsFutureContinuous := by
  obtain ⟨V,e,hz,hV,hVz,hc,hf,_⟩ := R.exists_futureContinuous_tangent
  let h := hV.symm.subset
  let F := V.flow.restrict h
  let μ := V.conjugate.restrict V.flow h
  let E := V.toFullSupportPairIsometry h
  let e' := e.trans E
  have hz' : 0 ∈ e'.times := ⟨hz, by
    rw [V.toFullSupportPairIsometry_times]
    exact mem_Iic.mpr le_rfl⟩
  let j := fullSupportFlowIsometry μ (fun t => V.fullSupport ⟨t, h t.2⟩)
  refine ⟨F,μ,e',hz',R.nonempty_of_tangent_isometry e' hz',
    (e'.hasSingletonSlice_iff ⟨0,hz'⟩).mp R.terminal, ?_, ?_⟩
  · exact (j.isHConcentrated_iff _).mpr (hc.restrict V.flow h)
  · intro t
    exact (j.isFutureContinuousAt_iff t).mpr (MetricFlow.IsFutureContinuousAt.restrict
      V.flow h t (hf _))

end BryantBlueprint.PhysicalTangentSequence
