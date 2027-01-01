/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/

import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.SegmentIntegral
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.MeasureTheory.MeasurableMajorant

/-! Measurability and half-segment decomposition of actual arc-length integrals. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff _root_.Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Geometry.Curvature Geometry.Riemannian.Exponential
open Geometry.Riemannian.Geodesic Geometry.Riemannian.CovariantDerivativeAlong
open Geometry.Riemannian.Variation


section
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]


private local instance borelM : MeasurableSpace M := borel M
private local instance borelSpaceM : BorelSpace M := ⟨rfl⟩

/-- Actual squared-distance-weighted segment integrals admit a jointly
measurable pointwise majorant with the same product-volume a.e. values.
The majorant remains valid after evaluation on arbitrary comparison curves. -/
theorem exists_measurable_squared_minJoin_integral_majorant
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (e : M → ℝ≥0∞) (he : Measurable e) :
    ∃ F : M × M → ℝ≥0∞, Measurable F ∧
      (∀ xy, riemannianEDist I xy.1 xy.2 ^ 2 *
        (∫⁻ t in Icc (0 : ℝ) 1, e (minJoin g hEnorm xy.1 xy.2 t)) ≤ F xy) ∧
      (fun xy => riemannianEDist I xy.1 xy.2 ^ 2 *
        (∫⁻ t in Icc (0 : ℝ) 1, e (minJoin g hEnorm xy.1 xy.2 t))) =ᵐ[
          (Integral.Measure.riemannianVolumeMeasure I M g).prod
            (Integral.Measure.riemannianVolumeMeasure I M g)] F := by
  let : SecondCountableTopology M := by
    let : SecondCountableTopology H := I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact H M
  let μ := Integral.Measure.riemannianVolumeMeasure I M g
  have hc : Continuous (fun xy : M × M => riemannianEDist I xy.1 xy.2) := by
    let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (M := M) I
    let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
    exact continuous_fst.edist continuous_snd
  have hH := aemeasurable_lintegral_minJoin_Icc g hEnorm e he (0 : ℝ) 1
  have hsq : AEMeasurable (fun xy : M × M => riemannianEDist I xy.1 xy.2 ^ 2 *
      (∫⁻ t in Icc (0 : ℝ) 1, e (minJoin g hEnorm xy.1 xy.2 t))) (μ.prod μ) := by
    convert hc.measurable.aemeasurable.mul hH using 1
    funext xy
    simp only [Pi.mul_apply, pow_two, mul_assoc]
  exact hsq.exists_measurable_ge_ae_eq_ennreal

end
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
