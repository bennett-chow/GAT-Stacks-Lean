/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.SegmentInequality

/-! Actual segment-energy localization.
Source: CC96 Theorem2.11, pp198--200; CN15 published (3.112). -/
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

/-- Localize segment energy to any measurable set containing the actual joining curves. -/
theorem lintegral_minJoin_le_of_ball_domains_of_containment
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hn : 2 ≤ Module.finrank ℝ E) {q R : ℝ} (hq : 0 ≤ q)
    {A B W V : Set M} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hV : MeasurableSet V)
    (hcross : ∀ x ∈ A, ∀ y ∈ B, riemannianEDist I x y < ENNReal.ofReal R)
    (hballs : ∀ x ∈ A ∪ B,
      {y : M | riemannianEDist I x y < ENNReal.ofReal R} ⊆ W)
    (hRic : ricciBoundedBelowOn g W
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (hpath : ∀ x ∈ A, ∀ y ∈ B, ∀ t ∈ Icc (0 : ℝ) 1,
      minJoin g hEnorm x y t ∈ V)
    (e : M → ℝ≥0∞) (he : Measurable e) :
    (∫⁻ xy in A ×ˢ B, riemannianEDist I xy.1 xy.2 *
      (∫⁻ t in Icc (0 : ℝ) 1, e (minJoin g hEnorm xy.1 xy.2 t))
      ∂((riemannianVolumeMeasure I M g).prod (riemannianVolumeMeasure I M g))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R)) * ENNReal.ofReal R *
        (riemannianVolumeMeasure I M g A + riemannianVolumeMeasure I M g B) *
        ∫⁻ y in V, e y ∂riemannianVolumeMeasure I M g := by
  classical
  have H := lintegral_minJoin_le_of_ball_domains g hEnorm hn hq hA hB hcross hballs hRic
    (V.indicator e) (he.indicator hV)
  have heq :
      (∫⁻ xy in A ×ˢ B, riemannianEDist I xy.1 xy.2 *
        (∫⁻ t in Icc (0 : ℝ) 1, (V.indicator e) (minJoin g hEnorm xy.1 xy.2 t))
        ∂((riemannianVolumeMeasure I M g).prod (riemannianVolumeMeasure I M g))) =
      ∫⁻ xy in A ×ˢ B, riemannianEDist I xy.1 xy.2 *
        (∫⁻ t in Icc (0 : ℝ) 1, e (minJoin g hEnorm xy.1 xy.2 t))
        ∂((riemannianVolumeMeasure I M g).prod (riemannianVolumeMeasure I M g)) := by
    apply setLIntegral_congr_fun (hA.prod hB)
    intro xy hxy
    dsimp only
    congr 1
    apply setLIntegral_congr_fun measurableSet_Icc
    intro t ht
    exact indicator_of_mem (hpath xy.1 hxy.1 xy.2 hxy.2 t ht) e
  rw [heq, setLIntegral_indicator hV] at H
  exact H.trans (mul_le_mul' le_rfl (lintegral_mono_set inter_subset_left))

end
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
