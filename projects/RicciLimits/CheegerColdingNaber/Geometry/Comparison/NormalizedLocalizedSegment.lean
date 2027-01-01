/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.LocalizedSegment
import CheegerColdingNaber.MeasureTheory.ConditionalAverage

/-! Actual normalized localized segment inequality with source-volume cancellation.
Sources: CC96 Theorem2.11, pp198--200; CN15 published (3.112). -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff _root_.Topology ENNReal ProbabilityTheory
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

/-- Normalized endpoint averages cancel one source-volume factor in the genuine
localized segment inequality. No absolute lower volume bound is required. -/
theorem lintegral_cond_pair_minJoin_le_of_containment
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hn : 2 ≤ Module.finrank ℝ E) {q R : ℝ} (hq : 0 ≤ q)
    {S W V : Set M} (hS : MeasurableSet S) (hV : MeasurableSet V)
    (hS0 : riemannianVolumeMeasure I M g S ≠ 0)
    (hSfin : riemannianVolumeMeasure I M g S ≠ ⊤)
    (hcross : ∀ x ∈ S, ∀ y ∈ S, riemannianEDist I x y < ENNReal.ofReal R)
    (hballs : ∀ x ∈ S, {y : M | riemannianEDist I x y < ENNReal.ofReal R} ⊆ W)
    (hRic : ricciBoundedBelowOn g W
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (hpath : ∀ x ∈ S, ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, minJoin g hEnorm x y t ∈ V)
    (e : M → ℝ≥0∞) (he : Measurable e) :
    (∫⁻ x, ∫⁻ y, riemannianEDist I x y * (∫⁻ t in Icc (0 : ℝ) 1,
      e (minJoin g hEnorm x y t)) ∂(riemannianVolumeMeasure I M g)[|S]
      ∂(riemannianVolumeMeasure I M g)[|S]) ≤
      2 * ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R)) * ENNReal.ofReal R *
      (riemannianVolumeMeasure I M g S)⁻¹ * ∫⁻ z in V, e z ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : SigmaFinite μ := riemannianVolumeMeasure_sigmaFinite g
  let P := fun xy : M × M => riemannianEDist I xy.1 xy.2 *
    (∫⁻ t in Icc (0 : ℝ) 1, e (minJoin g hEnorm xy.1 xy.2 t))
  have hm : AEMeasurable P (μ.prod μ) := aemeasurable_lintegral_minJoin_Icc g hEnorm e he _ _
  have H := lintegral_minJoin_le_of_ball_domains_of_containment g hEnorm hn hq hS hS hV
    hcross (by simpa only [union_self] using hballs) hRic hpath e he
  change (∫⁻ xy in S ×ˢ S, P xy ∂μ.prod μ) ≤ _ at H
  calc
    _ = (μ S)⁻¹ * ((μ S)⁻¹ * ∫⁻ xy in S ×ˢ S, P xy ∂μ.prod μ) := by
      simp only [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hS0), setLIntegral_prod P hm.restrict]
    _ ≤ (μ S)⁻¹ * ((μ S)⁻¹ *
        (ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
          Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R)) * ENNReal.ofReal R *
        (μ S + μ S) * ∫⁻ z in V, e z ∂μ)) := mul_le_mul' le_rfl (mul_le_mul' le_rfl H)
    _ = _ := by
      rw [← two_mul (μ S)]
      calc
        _ = 2 * ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
            Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R)) * ENNReal.ofReal R *
            ((μ S)⁻¹ * μ S) * (μ S)⁻¹ * ∫⁻ z in V, e z ∂μ := by ring
        _ = _ := by rw [ENNReal.inv_mul_cancel hS0 hSfin, mul_one]
end
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
