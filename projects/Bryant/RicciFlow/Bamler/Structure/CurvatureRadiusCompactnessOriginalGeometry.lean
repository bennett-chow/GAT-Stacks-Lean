/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.CurvatureRadiusCompactnessOriginalSupport
import RicciFlow.Bamler.MetricFlow.RegularChartRelativeOpenUnscathed
import RicciFlow.Bamler.Regularity.CurvatureRadius

/-! # Actual original neighborhoods in the full terminal support flow

A strict original curvature-radius bound gives the same-radius unscathed
ordinary open parabolic neighborhood and its actual regular-spacetime
curvature bound. The full terminal support point is retained, while the open
future time window may end at that terminal time.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal
universe u
namespace Bamler.SmoothFlow
open MetricFlow
private local instance {n : ℕ} [NeZero n] :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

/-- Original curvature radius produces the actual full-support neighborhood
geometry at the unchanged radius, with a possibly terminal open future face. -/
theorem originalSupport_geometry_of_lt_curvatureRadius
    {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {D : RealTimeInterval} (Q : SolutionOn (I := 𝓡 n) (M := M) D)
    (hD : D.carrier.OrdConnected) (hleft : ∀ t ∈ D.carrier, ∃ s ∈ D.carrier, s < t)
    (hf : RicciFlow.Geometry.Flow.IsRicciFlowOn Q.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn Q.base.metric D.carrier K)
    {T : ℝ} (hT : IsGreatest D.carrier T) (pole : M) :
    let F := (MetricFlowPair.ofConjugateHeatFlowSupport
      ((metricFlowOfRicciFlowOn hD hf hK).conjugateHeatKernelOfGreatest hT pole)).flow
    ∀ (hIn : D.carrier.Nontrivial)
      (hc : ∀ a b : F.RegularChart, a.toRegularPartChart.Compatible b.toRegularPartChart)
      (q : F.SpaceTime), (q.time : ℝ) < T → ∀ R Tm Tp : ℝ,
      0 < R → Tm ≤ R ^ 2 → Tp ≤ R ^ 2 → (q.time : ℝ) + Tp ≤ T →
      ENNReal.ofReal R < curvatureRadius Q q.point.val q.time →
      let S := F.regularPartSpacetime hD hIn hc
      ∃ hq : q ∈ F.regularPart,
        S.IsOpenUnscathed ⟨q, hq⟩ R Tm Tp ∧
        S.RmBoundedOn (S.openParabolicNbhd ⟨q, hq⟩ R Tm Tp) (R ^ 2)⁻¹ := by
  intro F hIn hc q hqT R Tm Tp hR hm hp hfuture hradius S
  rcases q with ⟨t, a⟩
  let c := ricciFlowHeatKernelSupportRegularChart hD hleft hf hK hT pole
  have ht : (t : ℝ) ∈ c.openTimes := ⟨⟨t.2, hqT⟩, inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hqT))⟩
  have hq : (⟨t, a⟩ : F.SpaceTime) ∈ F.regularPart :=
    isRegularPoint_ricciFlowHeatKernelSupport_of_lt hD hleft hf hK hT pole ⟨t, a⟩ hqT
  have hcenter : c.toRegularPartChart (a.val, ⟨t, ht⟩) = ⟨⟨t, a⟩, hq⟩ := Subtype.ext rfl
  have hwin : Ioo ((t : ℝ) - Tm) ((t : ℝ) + Tp) ∩ D.carrier ⊆ c.openTimes := by
    intro s hs
    have hsT : s < T := hs.1.2.trans_le hfuture
    exact ⟨⟨hs.2, hsT⟩, inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hsT))⟩
  refine ⟨hq, ?_, ?_⟩
  · rw [← hcenter]
    let : CompactSpace c.Carrier := (inferInstance : CompactSpace M)
    exact c.isOpenUnscathed_toRegularPartChart_of_relative_window hD hIn hc a.val ht hR
      (isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _)) hwin
  · apply c.rmBoundedOn_of_curvDerivNorm_le hD hIn hc
    intro z hz
    obtain ⟨y, hy, s, _, hsurv⟩ := S.mem_parabolicNbhd.mp hz.1
    have hyt : y.val.time = t := Subtype.ext hy.1
    rcases y with ⟨⟨ty, b⟩, hyreg⟩
    dsimp only at hyt
    subst ty
    have hball := hy.2
    change S.sliceEDist t ⟨⟨t, a⟩, hq⟩ ⟨⟨t, b⟩, hyreg⟩ < ENNReal.ofReal R at hball
    rw [F.regularPartSpacetime_sliceEDist hD hIn hc t a b hq hyreg,
      regularSliceEDist_ricciFlowHeatKernelSupport hD hleft hf hK hT pole t hqT] at hball
    have hs : s ∈ Ioo ((t : ℝ) - Tm) ((t : ℝ) + Tp) := hsurv.time_eq ▸ hz.2
    have hsD := hsurv.mem_interval
    have hcs : s ∈ c.openTimes := hwin ⟨hs, hsD⟩
    have hby : c.toRegularPartChart (b.val, ⟨t, ht⟩) = ⟨⟨t, b⟩, hyreg⟩ := Subtype.ext rfl
    have hez : c.toRegularPartChart (b.val, ⟨s, hcs⟩) = z := by
      have hw := RicciFlowSpacetime.survivesTo_chart_of_mem_times (𝓢 := S)
        (φ := c.toRegularPartChart) ⟨c, rfl⟩ b.val ht hcs
      rw [hby] at hw
      exact hw.unique hsurv
    refine ⟨(b.val, ⟨s, hcs.1⟩), hcs, congrArg Subtype.val hez, ?_⟩
    change Real.sqrt (Tensor0SBundle.normSq0S (Q.base.metric s) b.val 4
      (Q.base.rm04 s b.val)) ≤ (R ^ 2)⁻¹
    have hb := isCurvatureRadius_of_lt Q hR hradius
    simpa only [inv_pow] using hb.2 s hsD
      (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩) b.val hball

end Bamler.SmoothFlow
