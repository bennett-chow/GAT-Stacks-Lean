/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CenteredCoordinateBoundsOnChart
import RicciFlow.VolumeDichotomy.CenteredLimitGeometricExtraction
import RicciFlow.VolumeDichotomy.LocalSignCommonGradient
import RicciFlow.VolumeDichotomy.CenteredSpacetimeValues

/-! # Actual terminal centered potential extraction on the fixed flow chart -/
noncomputable section
open Bundle Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- Actual centered potentials have a smooth terminal coordinate limit on one
open neighborhood of the chart center. No scalar derivative bounds are assumed. -/
theorem CenteredSmoothFlowChart.exists_centered_potential_limit
    (hn : normalizedGradientRicciSoliton g f) {x : ℕ → M} {m h r R : ℝ} (hm : 0 < m)
    (hfloor : ∀ n, m ≤ metricScalarAt g (x n)) (hh : 0 < h)
    (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (hm.trans_le (hfloor n))) x
      (-h) h (by linarith) r R)
    (hf : Tendsto (fun n => f (x n)) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (x n) / f (x n)) atTop (𝓝 0)) :
    let p := c.domain.basepoint
    ∃ (W : Set E) (ρ : ℕ → ℕ) (uLim : E → ℝ),
      IsOpen W ∧ extChartAt 𝓘(ℝ, E) p p ∈ W ∧ W ⊆ (extChartAt 𝓘(ℝ, E) p).target ∧
      StrictMono ρ ∧ ContDiffOn ℝ ∞ uLim W ∧
      MapCInfConvergenceOnCompacts W
        (fun n => scalarOnE (I := 𝓘(ℝ, E)) p (c.rowPotential hn (ρ n) 0)) uLim ∧
      (∀ᶠ n in atTop, ∀ z ∈ W,
        |scalarOnE (I := 𝓘(ℝ, E)) p (c.rowPotential hn n 0) z| ≤ 3) := by
  intro p
  obtain ⟨W, hW, hpW, hWt, hzero, hDzero⟩ :=
    c.exists_centered_coordinate_bounds hn hm hfloor hh hf
  have h0 : (0 : ℝ) ∈ Icc (-h) h := ⟨by linarith, hh.le⟩
  have hgram (i j : Fin (Module.finrank ℝ E)) : MapCInfConvergenceOnCompacts W
      (fun n => chartGramOnE (c.rowMetric hn n 0) p i j)
      (chartGramOnE (c.flow.family.metric 0) p i j) := by
    intro K hK hKW
    exact chartGram_mapCInf_of_metricConvergence _ _ c.domain.metric
      (c.metricConvergence h0) p i j K hK (hKW.trans hWt)
  obtain ⟨ρ, uLim, hρ, hu, hconv⟩ := centeredLimit_extract_of_intrinsic_hessian
    (fun n => c.rowMetric hn n 0) (c.flow.family.metric 0) (fun n => c.rowPotential hn n 0)
    p hW hWt hgram (fun n => metricScalarAt g (x (c.seq n)))
    (fun n => f (x (c.seq n))) (fun _ => 1) hm
    (Eventually.of_forall fun n => hfloor (c.seq n)) (hf.comp c.seq_strict.tendsto_atTop)
    (hq.comp c.seq_strict.tendsto_atTop) (B := 1) (by simp)
    (by
      intro n y v w
      simpa only [mul_one, sub_zero] using localSign_pullback_centered_hessian hn
        (hm.trans_le (hfloor (c.seq n))) (hm.trans_le (hfloor (c.seq n)))
        (f (x (c.seq n))) (c.chartMap n) (c.localDiffeo n) y v w)
    (fun K _ hKW => ⟨3, hzero.mono fun n hn z hz => hn z (hKW hz)⟩) hDzero
  exact ⟨W, ρ, uLim, hW, hpW, hWt, hρ, hu, hconv, hzero⟩

end RicciFlow.VolumeDichotomy
