/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularSliceNormalizedChartMetric
import RicciFlow.VolumeDichotomy.ClosedRegularSliceBilinearMetricJets

/-! # Smooth convergence in the fixed normalized comparison chart -/
noncomputable section
open Bundle Set DifferentialGeometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

set_option synthInstance.maxHeartbeats 200000 in
-- Pullback of the metric uses the product of two nested operator spaces.
/-- Every metric jet on the closed rows converges in the same limiting
Euclidean gauge used for the pullback identity of the transition. -/
theorem closedRegularSlice_normalized_metric_jets
    (G : ℕ → SmoothRiemannianMetric I M) (g R : SmoothRiemannianMetric I M)
    (hg : MetricCInfConvergenceOnCompacts G g R) (p : M) :
    MapCInfConvergenceOnCompacts ((metricChartEuclideanEquiv g p).symm ⁻¹' (extChartAt I p).target)
      (fun n => closedRegularSliceNormalizedMetric g (G n) p)
      (closedRegularSliceNormalizedMetric g g p) := by
  let V := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let _ : NormedAddCommGroup V := inferInstanceAs
    (NormedAddCommGroup (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
  let _ : NormedSpace ℝ V := inferInstanceAs
    (NormedSpace ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
  let _ : FiniteDimensional ℝ V := inferInstanceAs
    (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
  let A : V ≃L[ℝ] E := (metricChartEuclideanEquiv g p).symm
  let T := (extChartAt I p).target
  let U := A ⁻¹' T
  let b (m : SmoothRiemannianMetric I M) (z : E) := chartGramBilin m p ((extChartAt I p).symm z)
  have hb (m : SmoothRiemannianMetric I M) : ContDiffOn ℝ ∞ (b m) T := by
    rw [contDiffOn_clm_apply]
    intro u
    rw [contDiffOn_clm_apply]
    intro v
    have smooth := ContDiffOn.sum (s := Finset.univ) fun i _ => ContDiffOn.sum (s := Finset.univ)
      fun j _ => ((chartGramOnE_contDiffOn m p i j).mul
        (contDiffOn_const (c := (chartModelBasis E).equivFun u i))).mul
        (contDiffOn_const (c := (chartModelBasis E).equivFun v j))
    simpa only [b,T,chartGramBilin_apply,chartGramOnE_def] using smooth
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  let _ : ProperSpace (E →L[ℝ] E →L[ℝ] ℝ) := by
    with_unfolding_all exact FiniteDimensional.proper ℝ (E →L[ℝ] E →L[ℝ] ℝ)
  let _ : ProperSpace (V →L[ℝ] E) := by
    with_unfolding_all exact FiniteDimensional.proper ℝ (V →L[ℝ] E)
  have hT : IsOpen T := isOpen_extChartAt_target p
  have hU : IsOpen U := hT.preimage A.continuous
  have hmap : MapsTo A U T := fun _ hx => hx
  have h := MapCInfConvergenceOnCompacts.pullbackForm_comp_fderiv hU hT
    (mapCInfConvergence_const (A : V → E))
    (closedRegularSlice_bilinear_jets_of_metric_convergence G g R hg p)
    (fun _ => A.contDiff.contDiffOn) A.contDiff.contDiffOn
    (fun n => hb (G n)) (hb g) hmap (fun _ => hmap)
  change MapCInfConvergenceOnCompacts U
    (fun n z => (b (G n) (A z)).bilinearComp A.toContinuousLinearMap A.toContinuousLinearMap)
    (fun z => (b g (A z)).bilinearComp A.toContinuousLinearMap A.toContinuousLinearMap)
  simpa only [ContinuousLinearEquiv.fderiv, pullbackForm, b] using h

end RicciFlow.VolumeDichotomy
