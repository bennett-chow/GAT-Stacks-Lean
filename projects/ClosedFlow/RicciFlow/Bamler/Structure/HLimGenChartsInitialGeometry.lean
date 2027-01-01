/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.HLimGenControlledChart
import RicciFlow.Bamler.Structure.HLimGenChartsScalarVanish
import RicciFlow.Bamler.Structure.HLimGenOpenLeaves
import RicciFlow.Bamler.Structure.HLimGenWindowHamilton

/-! # hLim general-`n` port, row 18 part: chart initial geometry, closed

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, TeX line 7147. Proof of the frozen
`ChartsInitialGeometryStatementGen E n` (`HLimGenOpenLeaves.lean`) for every `n`, directly
(not through the n=4 bridge).

* `chartsInitialGeometryGen_of_children'`: the assembly of `chartsInitialGeometry_of_children'`
  in dimension `n`, over the two Gen children (controlled charts, `HLimGenControlledChart`;
  scalar vanishing, `HLimGenChartsScalarVanish`). It uses `2 ≤ n` only for the sharp
  Euclidean isoperimetric inequality `euclideanC1Isoperimetric`.
* `chartsInitialGeometryGen n`: no binder.
* `forwardWindowShiGen n`, `forwardFlatChartsGen n`: rows 3 and 5 with no binder.
-/

set_option autoImplicit false

noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open RicciFlow.Geometry.ModelChange
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Geometry.Comparison.Isoperimetry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Charts give almost-Euclidean balls, in dimension `n`** (TeX line 7147), over the two Gen
children. The proof of `chartsInitialGeometry_of_children'`; the constants `min δ (1 / 2)`,
`η = η(dim E, δ)` (`exists_isoperimetric_chart_error`), `min η (1 / 2)`, `3 r` and `1 / r²`
are fixed before the eventual statement in `i`. -/
theorem chartsInitialGeometryGen_of_children' {n : ℕ}
    (hA : ChartsControlledChartStatementGen'.{u} E n)
    (hB : ChartsScalarVanishStatementGen.{u} E n) :
    ChartsInitialGeometryStatementGen.{u} E n := by
  intro hn h2n X T p U ψ hconv δ hδ r hr K hK
  have hδ'0 : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
  have hδ'1 : min δ (1 / 2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ'δ : min δ (1 / 2) ≤ δ := min_le_left _ _
  obtain ⟨η, hη, hη1, hloss⟩ := exists_isoperimetric_chart_error (Module.finrank ℝ E) hδ'0 hδ'1
  have hlam0 : 0 < min η (1 / 2) := lt_min hη (by norm_num)
  have hlamη : min η (1 / 2) ≤ η := min_le_left _ _
  have hlam2 : min η (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hAev := hA hn h2n X T p U ψ hconv (min η (1 / 2)) hlam0 (by linarith) (3 * r)
    (by positivity) K hK
  have hBev := hB hn h2n X T p U ψ hconv (1 / r ^ 2) (by positivity)
    (Metric.cthickening (3 * r) K) hK.cthickening
  filter_upwards [hAev, hBev] with i hAi hBi x hx
  obtain ⟨Φ, hsrc, h0, himg, hmet⟩ := hAi x hx
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (2 * r) ⊆
      Φ.source := by
    rw [hsrc]
    exact Metric.closedBall_subset_ball (by linarith)
  have h2r : (0 : ℝ) ≤ 2 * r := by positivity
  have hcpt : IsCompact (riemannianClosedBallOf
      (DifferentialGeometry.euclideanMetric
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) 0 (2 * r)) := by
    rw [riemannianClosedBallOf_euclideanMetric' _ h2r]
    exact isCompact_closedBall _ _
  have hsrc' : riemannianClosedBallOf
      (DifferentialGeometry.euclideanMetric
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) 0 (2 * r) ⊆ Φ.source := by
    rw [riemannianClosedBallOf_euclideanMetric' _ h2r]
    exact hsub
  have hlower : ∀ z ∈ riemannianClosedBallOf
      (DifferentialGeometry.euclideanMetric
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) 0 (2 * r),
      ∀ v : TangentSpace (𝓡 (Module.finrank ℝ E)) z,
      (1 - min η (1 / 2)) ^ 2 * (DifferentialGeometry.euclideanMetric
          (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).inner z v v ≤
        (modelChangedMetric ((X i).data.S.base.metric (T i))).inner (Φ z)
          (mfderiv (𝓡 (Module.finrank ℝ E)) (𝓡 (Module.finrank ℝ E)) Φ z v)
          (mfderiv (𝓡 (Module.finrank ℝ E)) (𝓡 (Module.finrank ℝ E)) Φ z v) := by
    intro z hz v
    have h := (hmet z (hsrc' hz) v).1
    have hv : (DifferentialGeometry.euclideanMetric
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).inner z v v =
        @norm (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) _ v ^ 2 :=
      real_inner_self_eq_norm_sq (show EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) from v)
    rw [hv]
    exact h
  have hb := DifferentialGeometry.riemannianBallOf_subset_image_ball_of_buffered
    (DifferentialGeometry.euclideanMetric (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (modelChangedMetric ((X i).data.S.base.metric (T i))) Φ 0 (by linarith) hcpt hsrc' hlower
  have hball : riemannianBallOf (modelChangedMetric ((X i).data.S.base.metric (T i)))
      (ψ i x : ModelChanged E (X i).data.M) r ⊆ Φ '' Metric.closedBall 0 (2 * r) := by
    intro y hy
    have hy' : y ∈ riemannianBallOf (modelChangedMetric ((X i).data.S.base.metric (T i)))
        (Φ 0) ((1 - min η (1 / 2)) * (2 * r)) := by
      rw [h0]
      exact riemannianBallOf_mono _ _ (by nlinarith) hy
    obtain ⟨z, hz, rfl⟩ := hb hy'
    rw [riemannianBallOf_euclideanMetric] at hz
    exact ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
  have hC : IsCompact (Φ '' Metric.closedBall 0 (2 * r)) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (Φ.contMDiffOn_toFun.continuousOn.mono hsub)
  have hCT : Φ '' Metric.closedBall 0 (2 * r) ⊆ Φ.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact Φ.map_source' (hsub hz)
  have hcl := closure_minimal hball hC.isClosed
  have hKc := hC.of_isClosed_subset isClosed_closure hcl
  have hmetη : ∀ z ∈ Φ.source, ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
      (1 - η) ^ 2 * ‖v‖ ^ 2 ≤
        (modelChangedMetric ((X i).data.S.base.metric (T i))).inner (Φ z)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
            (𝓡 (Module.finrank ℝ E)) Φ z v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
            (𝓡 (Module.finrank ℝ E)) Φ z v) ∧
      (modelChangedMetric ((X i).data.S.base.metric (T i))).inner (Φ z)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
            (𝓡 (Module.finrank ℝ E)) Φ z v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
            (𝓡 (Module.finrank ℝ E)) Φ z v) ≤ (1 + η) ^ 2 * ‖v‖ ^ 2 := by
    intro z hz v
    obtain ⟨h1, h2⟩ := hmet z hz v
    have e1 : (1 - η) ^ 2 ≤ (1 - min η (1 / 2)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have e2 : (1 + min η (1 / 2)) ^ 2 ≤ (1 + η) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    exact ⟨le_trans (mul_le_mul_of_nonneg_right e1 (sq_nonneg _)) h1,
      le_trans h2 (mul_le_mul_of_nonneg_right e2 (sq_nonneg _))⟩
  have hAE := almostEuclideanOn_of_controlled_chart (euclideanC1Isoperimetric (by omega))
    (modelChangedMetric ((X i).data.S.base.metric (T i))) Φ hη hη1 hmetη hloss hKc
    (hcl.trans hCT)
  refine ⟨fun y hy => ?_, fun Ω h1 h2 h3 h4 => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hball hy
    obtain ⟨w, hw, hwz⟩ := himg z (hsub hz)
    have hwK : w ∈ Metric.cthickening (3 * r) K :=
      Metric.mem_cthickening_of_dist_le w x (3 * r) K hx (Metric.mem_closedBall.mp hw)
    have hs := hBi w hwK
    have he := metricScalarAt_modelChanged ((X i).data.S.base.metric (T i))
      (ψ i w : ModelChanged E (X i).data.M)
    rw [hwz, he]
    linarith [(abs_le.mp hs).1]
  · have hiso := hAE Ω h1 h2 h3 h4
    unfold IsoperimetricInequality at hiso ⊢
    exact le_trans (by gcongr) hiso

/-- **`ChartsInitialGeometryStatementGen E n`, with no binder**, for every `n`. -/
theorem chartsInitialGeometryGen (n : ℕ) : ChartsInitialGeometryStatementGen.{u} E n :=
  chartsInitialGeometryGen_of_children' (chartsControlledChartStatementGen' n)
    (chartsScalarVanishGen n)

/-- **Row 3, `ForwardWindowShiStatementGen E n`, with no binder.** -/
theorem forwardWindowShiGen (n : ℕ) : ForwardWindowShiStatementGen.{u} E n :=
  forwardWindowShiGen_of_initialGeometry (chartsInitialGeometryGen n)

/-- **Row 5, `ForwardFlatChartsStatementGen E n`, with no binder.** -/
theorem forwardFlatChartsGen (n : ℕ) : ForwardFlatChartsStatementGen.{u} E n :=
  forwardFlatChartsGen_of_initialGeometry (chartsInitialGeometryGen n)

end RicciFlow.Bamler.Structure
