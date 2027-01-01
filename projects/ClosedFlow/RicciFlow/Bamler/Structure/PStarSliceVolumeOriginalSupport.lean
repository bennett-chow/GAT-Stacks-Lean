/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PStarSliceVolumeSource
import RicciFlow.Bamler.MetricFlow.SupportAmbientRegularChart
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhoodSupport
import RicciFlow.Bamler.MetricFlow.ChartRealization

/-!
# Actual P-star volume in the original terminal support spacetime

The full terminal-kernel support flow retains its terminal pole. At each strict
past time its ambient canonical chart has the original manifold and metric.
The actual P-star region has exactly the original membership condition under
the support inclusion, so the original uniform volume bound controls its
regular-spacetime slice content. Only the measured slice is restricted to the
strict past; the P-star pole remains in the full supported flow.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Volume
open RicciFlow.Geometry
open Bamler.MetricFlow Bamler.SmoothFlow
open scoped Manifold ContDiff ENNReal NNReal

namespace RicciFlow.Bamler.Structure
universe u

private theorem sliceVolume_eq_sliceOf {I : Set ℝ} {M : Type u} [TopologicalSpace M]
    (𝓢 : RicciFlowSpacetime I M) (t : ℝ) (S : Set M) :
    𝓢.sliceVolume t S = 𝓢.sliceVolume t (𝓢.sliceOf S t) := by
  apply le_antisymm
  · refine iSup_le fun k => iSup_le fun φ => iSup_le fun hφ => iSup_le fun ht =>
      iSup_le fun U => iSup_le fun hU => iSup_le fun hS => iSup_le fun hd => ?_
    have hSt (j : Fin k) : 𝓢.chartSliceImage (φ j) t (U j) ⊆ 𝓢.sliceOf S t := by
      intro z hz
      refine ⟨hS j hz, ?_⟩
      obtain ⟨y, _, hty, rfl⟩ := hz
      exact 𝓢.time_chart_apply _ _
    exact le_iSup_of_le k (le_iSup_of_le φ (le_iSup_of_le hφ (le_iSup_of_le ht
      (le_iSup_of_le U (le_iSup_of_le hU (le_iSup_of_le hSt (le_iSup_of_le hd le_rfl)))))))
  · exact 𝓢.sliceVolume_mono inter_subset_left

variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

/-- The original geometric upper bound controls the actual regular-spacetime
content of a literal P-star neighborhood in the full terminal support flow. -/
theorem sliceVolume_parabolicNeighborhood_le_originalSupport
    {D : RealTimeInterval} (S : SolutionOn (I := 𝓡 n) (M := M) D)
    (hD : D.carrier.OrdConnected) (hreg : interior D.carrier ⊆ D.regular)
    (hleft : ∀ t ∈ D.carrier, ∃ s ∈ D.carrier, s < t)
    (hf : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {T : ℝ} (hT : IsGreatest D.carrier T) (pole : M)
    {a : ℝ} (hslab : Icc a T ⊆ D.carrier)
    (A Tm Tp : ℝ≥0) {α : ℝ} (hα : 0 < α)
    (hpast : a ≤ T - ((Tm : ℝ) + α)) :
    let F := (_root_.Bamler.MetricFlowPair.ofConjugateHeatFlowSupport
      ((metricFlowOfRicciFlowOn hD hf hK).conjugateHeatKernelOfGreatest hT pole)).flow
    ∀ (hIn : D.carrier.Nontrivial)
      (hcompat : ∀ b d : F.RegularChart, b.toRegularPartChart.Compatible d.toRegularPartChart)
      (q : F.SpaceTime) (hq : (q.time : ℝ) = T),
      let hb : (q.time : ℝ) - Tm ∈ D.carrier := by
        rw [hq]; exact hslab ⟨by linarith only [hpast, hα], sub_le_self _ Tm.coe_nonneg⟩
      ∀ (t : D.carrier), a ≤ (t : ℝ) → (t : ℝ) < T →
        (F.regularPartSpacetime hD hIn hcompat).sliceVolume t
          (((↑) : F.regularPart → F.SpaceTime) ⁻¹' F.parabolicNeighborhood q A Tm Tp hb) ≤
          ENNReal.ofReal (transportSliceVolumeConstant n A Tm Tp α) := by
  intro F hIn hcompat q hq hb t hat htt
  let G := metricFlowOfRicciFlowOn hD hf hK
  let c := ricciFlowHeatKernelSupportRegularChart hD hleft hf hK hT pole
  let St := F.regularPartSpacetime hD hIn hcompat
  have hct : (t : ℝ) ∈ c.openTimes :=
    ⟨⟨t.2, htt⟩, inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds htt))⟩
  let V : Set M := {y | (⟨t, y⟩ : G.SpaceTime) ∈
    G.parabolicNeighborhood ⟨q.time, q.point.val⟩ A Tm Tp hb}
  have hcover : St.sliceOf
      (((↑) : F.regularPart → F.SpaceTime) ⁻¹'
        F.parabolicNeighborhood q A Tm Tp hb) t ⊆
        St.chartSliceImage c.toRegularPartChart t V := by
    rintro ⟨⟨tz, zp⟩, hzreg⟩ hz
    have hzt : tz = t := Subtype.ext hz.2
    subst tz
    refine ⟨zp.val, ?_, hct, ?_⟩
    · have hmem :=
        (_root_.Bamler.MetricFlowPair.mem_parabolicNeighborhood_ofConjugateHeatFlowSupport_iff
          (G.conjugateHeatKernelOfGreatest hT pole) q ⟨t, zp⟩ A Tm Tp hb).mp hz.1
      exact hmem
    · apply Subtype.ext
      rfl
  have hvol : St.sliceVolume t
      (((↑) : F.regularPart → F.SpaceTime) ⁻¹'
        F.parabolicNeighborhood q A Tm Tp hb) ≤
      riemannianVolumeMeasure (𝓡 n) M (S.base.metric t) V := by
    rw [sliceVolume_eq_sliceOf]
    exact RicciFlowSpacetime.sliceVolume_le_of_subset_chartSliceImage
      (𝓢 := St) (φ := c.toRegularPartChart) ⟨c, rfl⟩ hct hcover
  have haT : a < T := by linarith only [hpast, hα, Tm.coe_nonneg]
  have horiginal := volume_parabolicNeighborhood_slice_le_of_ricciFlowOn
    S hD hreg hf hK haT hslab A Tm Tp hα
      (⟨q.time, q.point.val⟩ : G.SpaceTime) hq.le
        (by simpa only [hq] using hpast) t ⟨hat, htt.le⟩
  exact hvol.trans (by simpa only [V, sliceVolume, finrank_euclideanSpace_fin] using horiginal)

end RicciFlow.Bamler.Structure
