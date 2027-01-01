/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceChartAmbientApproximation
import RicciFlow.Analysis.Manifold.Coarea.FiberChartOfAmbientChart
import RicciFlow.Analysis.Manifold.Coarea.SelectedFiberAmbientDistance
import RicciFlow.Analysis.Manifold.Coarea.TwoScalarGramLinearAction
import RicciFlow.Geometry.Metric.ModelChange

/-! # Uniform slice charts on selected fibers, from the ambient approximation

Assembly (child C5) of `SelectedFiberSliceChartStatement`, Bamler III
(arXiv:2009.03243v2), Lemma `Lem_almost_eucl_slice_loc`, chart form. An
intrinsic ball of the fiber lies in the ambient ball of the same radius. At each
of its points the ambient approximation gives an almost isometric chart in
which the transformed coordinates are almost linear; the fiber chart of
`exists_fiber_chart_of_ambient_chart` then has hop constant `ρ₀/20` and metric
constants `P = Q = 2`, and the transformed Gram bound gives `√det G ≤ 2 / det B`.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- Uniform slice charts on selected fibers from the ambient approximation. -/
theorem selectedFiberSliceChartStatement_of_ambientApproximation
    (hAmb : SliceChartAmbientApproximationStatement.{u, uE}) :
    SelectedFiberSliceChartStatement.{u, uE} := by
  intro A
  obtain ⟨η₀, ρ₀, hη₀, hρ₀, H⟩ := hAmb A (1 / 100) (by norm_num)
  have hρ0 := hρ₀.1
  refine ⟨ρ₀ / 20, 2, 2, ⟨by positivity, by linarith only [hρ₀.2]⟩, by norm_num, by norm_num,
    η₀, hη₀, ?_⟩
  intro E _ _ _ hdim X e δ y w L htime hJ hy z q η s B hη hs hk h1 h2 hR hN hB hBy
  have ht : z.time ∈ Icc (-2 : ℝ) (-1) := by
    have := z.time_mem
    simp only [zero_sub] at this
    exact ⟨this.1.le, this.2.le⟩
  have has : ρ₀ / 20 * s = ρ₀ * s / 20 := by ring
  delta RegularTimeTwoScalarFiber.IntrinsicChartCover
  intro _ _ _ gL hhL _ _ _ gFiber x hx
  -- the hop center is within ambient distance `s/5` of the pole
  have hxd : riemannianEDistOf (X.data.S.base.metric z.time) q.1.1 x.1.1 <
      ENNReal.ofReal (s / 5) := by
    have hmc := RicciFlow.Geometry.Metric.modelChangeMetric_edist e
      (X.data.S.base.metric z.time) q.1.1 x.1.1
    have hfib := z.riemannianEDistOf_le_fiber q x
    refine (hmc.symm.le.trans hfib).trans_lt (hx.trans_le (ENNReal.ofReal_le_ofReal ?_))
    have : ρ₀ / 20 ≤ 1 / 200 := by linarith only [hρ₀.2]
    nlinarith only [this, hs.1]
  obtain ⟨ψ, Lc, hLc, hψ0, hsrc, hiso, hC1, hgram⟩ :=
    H E hdim X e δ y htime hJ hy q.1.1 z.time η s B ht hη hs hk h1 h2 hR hN hB hBy x.1.1 hxd
  have hq0 : y 0 z.time q.1.1 = z.first := q.1.2
  have hq1 : y 1 z.time q.1.1 = z.second := q.2
  have hfun : (fun v => WithLp.toLp 2 (fun i : Fin 2 =>
      splittingLinearAction B (poleShiftedCoordinates y z.time q.1.1) i z.time (ψ v))) =
      (fun v => WithLp.toLp 2 (fun i : Fin 2 =>
        B i 0 * (y 0 z.time (ψ v) - z.first) + B i 1 * (y 1 z.time (ψ v) - z.second))) := by
    funext v
    congr 1
    funext i
    simp only [splittingLinearAction, poleShiftedCoordinates, Fin.sum_univ_two, hq0, hq1]
  obtain ⟨Φ, hΦ0, hΦsrc, hΦcov, hΦlow, hΦup, hΦimg⟩ :=
    z.exists_fiber_chart_of_ambient_chart x B hB.ne' Lc hLc ψ (ρ := ρ₀ * s) (θ := 1 / 100)
      (by have := hρ₀.1; have := hs.1; positivity) ⟨by norm_num, le_rfl⟩ hψ0 hsrc hiso
      (fun v hv => by rw [← hfun]; exact (hC1 v hv).2)
  refine ⟨Φ, hΦ0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [has]; exact hΦsrc
  · intro y' hy'
    rw [has] at hy' ⊢
    exact hΦcov y' hy'
  · rw [has]; exact hΦlow
  · rw [has]; exact hΦup
  · intro y' hy'
    rw [has] at hy'
    obtain ⟨v, hv, hψv⟩ := hΦimg y' hy'
    have hg := hgram v hv
    rw [hψv] at hg
    exact sqrt_det_spatialTwoScalarGram_le_of_linear (n := 3) _ B (fun j => y j z.time)
      (fun j => y j z.time q.1.1)
      (fun i => by
        fin_cases i
        · exact z.firstSmooth.mdifferentiableAt (by simp)
        · exact z.secondSmooth.mdifferentiableAt (by simp)) hB hg

/-- Uniform slice charts on selected fibers, from the open chart child of the
ambient approximation. -/
theorem selectedFiberSliceChartStatement_of_c1Approximation
    (hC : SliceChartC1ApproximationStatement.{u, uE}) :
    SelectedFiberSliceChartStatement.{u, uE} :=
  selectedFiberSliceChartStatement_of_ambientApproximation
    (sliceChartAmbientApproximation_of_c1Approximation hC)

end RicciFlow.Bamler.Structure
