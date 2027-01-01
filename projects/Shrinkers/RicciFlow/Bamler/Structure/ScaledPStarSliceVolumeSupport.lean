/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ScaledPStarSliceVolumeSource
import RicciFlow.Bamler.Spacetime.SliceVolumeLocalization
import RicciFlow.Bamler.MetricFlow.SupportAmbientRegularChart
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhoodSupport
import RicciFlow.Bamler.MetricFlow.ChartRealization

/-! # Scaled P-star slice content in the original terminal support flow -/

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

variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

/-- Arbitrary centers in the original terminal support retain the scaled source-volume bound. -/
theorem sliceVolume_scaled_parabolicNeighborhood_le_originalSupport
    {D : RealTimeInterval} (S : SolutionOn (I := 𝓡 n) (M := M) D)
    (hD : D.carrier.OrdConnected) (hreg : interior D.carrier ⊆ D.regular)
    (hleft : ∀ t ∈ D.carrier, ∃ s ∈ D.carrier, s < t)
    (hf : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {T : ℝ} (hT : IsGreatest D.carrier T) (pole : M)
    {a : ℝ} (hslab : Icc a T ⊆ D.carrier)
    {r : ℝ≥0} (hr : 0 < (r : ℝ)) (A Tm Tp : ℝ≥0) {α : ℝ} (hα : 0 < α) :
    let F := (_root_.Bamler.MetricFlowPair.ofConjugateHeatFlowSupport
      ((metricFlowOfRicciFlowOn hD hf hK).conjugateHeatKernelOfGreatest hT pole)).flow
    ∀ (hIn : D.carrier.Nontrivial)
      (hcompat : ∀ b d : F.RegularChart, b.toRegularPartChart.Compatible d.toRegularPartChart)
      (q : F.SpaceTime) (hpast : a ≤ (q.time : ℝ) - ((Tm : ℝ) + α) * (r : ℝ) ^ 2),
      let hb : (q.time : ℝ) - (Tm * r ^ 2 : ℝ≥0) ∈ D.carrier :=
        hslab ⟨by
          change a ≤ (q.time : ℝ) - (Tm : ℝ) * (r : ℝ) ^ 2
          nlinarith only [hpast, mul_pos hα (sq_pos_of_pos hr)],
          (sub_le_self _ (NNReal.coe_nonneg _)).trans (hT.2 q.time.2)⟩
      ∀ (t : D.carrier), a ≤ (t : ℝ) → (t : ℝ) < T →
        (F.regularPartSpacetime hD hIn hcompat).sliceVolume t
          (((↑) : F.regularPart → F.SpaceTime) ⁻¹'
            F.parabolicNeighborhood q (A * r) (Tm * r ^ 2) (Tp * r ^ 2) hb) ≤
          ENNReal.ofReal (transportSliceVolumeConstant n A Tm Tp α * (r : ℝ) ^ n) := by
  intro F hIn hcompat q hpast hb t hat htt
  let G := metricFlowOfRicciFlowOn hD hf hK
  let c := ricciFlowHeatKernelSupportRegularChart hD hleft hf hK hT pole
  let St := F.regularPartSpacetime hD hIn hcompat
  have hct : (t : ℝ) ∈ c.openTimes :=
    ⟨⟨t.2, htt⟩, inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds htt))⟩
  let V : Set M := {y | (⟨t, y⟩ : G.SpaceTime) ∈
    G.parabolicNeighborhood ⟨q.time, q.point.val⟩ (A * r) (Tm * r ^ 2) (Tp * r ^ 2) hb}
  have hcover : St.sliceOf
      (((↑) : F.regularPart → F.SpaceTime) ⁻¹'
        F.parabolicNeighborhood q (A * r) (Tm * r ^ 2) (Tp * r ^ 2) hb) t ⊆
        St.chartSliceImage c.toRegularPartChart t V := by
    rintro ⟨⟨tz, zp⟩, hzreg⟩ hz
    have hzt : tz = t := Subtype.ext hz.2
    subst tz
    refine ⟨zp.val, ?_, hct, ?_⟩
    · have hmem :=
        (_root_.Bamler.MetricFlowPair.mem_parabolicNeighborhood_ofConjugateHeatFlowSupport_iff
          (G.conjugateHeatKernelOfGreatest hT pole) q ⟨t, zp⟩
          (A * r) (Tm * r ^ 2) (Tp * r ^ 2) hb).mp hz.1
      exact hmem
    · apply Subtype.ext
      rfl
  have hvol : St.sliceVolume t
      (((↑) : F.regularPart → F.SpaceTime) ⁻¹'
        F.parabolicNeighborhood q (A * r) (Tm * r ^ 2) (Tp * r ^ 2) hb) ≤
      riemannianVolumeMeasure (𝓡 n) M (S.base.metric t) V := by
    rw [St.sliceVolume_eq_sliceOf]
    exact RicciFlowSpacetime.sliceVolume_le_of_subset_chartSliceImage
      (𝓢 := St) (φ := c.toRegularPartChart) ⟨c, rfl⟩ hct hcover
  have hqT : (q.time : ℝ) ≤ T := hT.2 q.time.2
  have hbuffer : 0 < ((Tm : ℝ) + α) * (r : ℝ) ^ 2 :=
    mul_pos (add_pos_of_nonneg_of_pos Tm.coe_nonneg hα) (sq_pos_of_pos hr)
  have haT : a < T := by linarith only [hpast, hqT, hbuffer]
  have horiginal := volume_parabolicNeighborhood_scaled_slice_le_of_ricciFlowOn
    S hD hreg hf hK haT hslab hr A Tm Tp hα
      (⟨q.time, q.point.val⟩ : G.SpaceTime) hqT hpast t ⟨hat, htt.le⟩
  exact hvol.trans (by simpa only [V, sliceVolume, finrank_euclideanSpace_fin] using horiginal)

end RicciFlow.Bamler.Structure
