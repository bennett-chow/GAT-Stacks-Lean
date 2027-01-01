/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.SegmentInequality
import CheegerColdingNaber.MeasureTheory.MeasurableMajorant

/-! Actual two-endpoint minimizing-segment inequalities.
Source: Cheeger--Colding 1996, Theorem 2.11, printed pp. 198--200.
The local ball version has an explicit constant and a triple-ball Ricci domain. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff _root_.Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Geometry.Curvature Geometry.Riemannian.Exponential
open Geometry.Riemannian.Geodesic Geometry.Riemannian.CovariantDerivativeAlong
open Geometry.Riemannian.Variation Geometry.Riemannian.NormalCoordinates Integral.Measure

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

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The local segment inequality remains valid for actual a.e. measurable
nonnegative functions. A pointwise measurable majorant handles exceptional
sets without assuming their preimages under individual geodesics are null. -/
theorem lintegral_minJoin_le_of_subsets_ball_of_aemeasurable
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    {A B : Set M} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAsub : A ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hBsub : B ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hRic : ricciBoundedBelowOn g
      {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (e : M → ℝ≥0∞) (he : AEMeasurable e (riemannianVolumeMeasure I M g)) :
    (∫⁻ xy in A ×ˢ B, riemannianEDist I xy.1 xy.2 *
      (∫⁻ t in Icc (0 : ℝ) 1, e (minJoin g hEnorm xy.1 xy.2 t))
      ∂((riemannianVolumeMeasure I M g).prod (riemannianVolumeMeasure I M g))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r))) * ENNReal.ofReal (2 * r) *
        (riemannianVolumeMeasure I M g A + riemannianVolumeMeasure I M g B) *
        ∫⁻ y in {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)},
          e y ∂riemannianVolumeMeasure I M g := by
  obtain ⟨F, hF, heF, hae⟩ := he.exists_measurable_ge_ae_eq_ennreal
  have hb := lintegral_minJoin_le_of_subsets_ball g hEnorm hn o hq hr hA hB
    hAsub hBsub hRic F hF
  have hi : (∫⁻ y in {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)},
      F y ∂riemannianVolumeMeasure I M g) =
      ∫⁻ y in {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)},
        e y ∂riemannianVolumeMeasure I M g := lintegral_congr_ae hae.symm.restrict
  rw [hi] at hb
  apply le_trans ?_ hb
  apply lintegral_mono
  intro xy
  exact mul_le_mul' le_rfl (lintegral_mono (fun t => heF (minJoin g hEnorm xy.1 xy.2 t)))

end
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
