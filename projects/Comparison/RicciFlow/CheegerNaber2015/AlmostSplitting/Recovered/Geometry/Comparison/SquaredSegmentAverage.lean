/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.SegmentInequality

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

/-- Squared-distance segment averages have the explicit extra diameter factor
on actual endpoint subsets of a ball with the triple-ball Ricci lower bound. -/
theorem lintegral_squared_minJoin_le_of_subsets_ball
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    {A B : Set M} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAsub : A ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hBsub : B ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hRic : ricciBoundedBelowOn g
      {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (e : M → ℝ≥0∞) (he : Measurable e) :
    (∫⁻ xy in A ×ˢ B, riemannianEDist I xy.1 xy.2 ^ 2 *
      (∫⁻ t in Icc (0 : ℝ) 1, e (minJoin g hEnorm xy.1 xy.2 t))
      ∂((riemannianVolumeMeasure I M g).prod (riemannianVolumeMeasure I M g))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r))) * ENNReal.ofReal (2 * r) ^ 2 *
        (riemannianVolumeMeasure I M g A + riemannianVolumeMeasure I M g B) *
        ∫⁻ y in {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)},
          e y ∂riemannianVolumeMeasure I M g := by
  have hb := lintegral_minJoin_le_of_subsets_ball g hEnorm hn o hq hr hA hB hAsub hBsub hRic e he
  calc
    _ ≤ ∫⁻ xy in A ×ˢ B, ENNReal.ofReal (2 * r) * (riemannianEDist I xy.1 xy.2 *
        (∫⁻ t in Icc (0 : ℝ) 1, e (minJoin g hEnorm xy.1 xy.2 t)))
        ∂((riemannianVolumeMeasure I M g).prod (riemannianVolumeMeasure I M g)) := by
      apply setLIntegral_mono' (hA.prod hB)
      intro xy hxy
      have hd : riemannianEDist I xy.1 xy.2 ≤ ENNReal.ofReal (2 * r) := by
        calc
          _ ≤ riemannianEDist I xy.1 o + riemannianEDist I o xy.2 := riemannianEDist_triangle
          _ ≤ ENNReal.ofReal r + ENNReal.ofReal r :=
            add_le_add (by rw [riemannianEDist_comm]; exact (hAsub hxy.1).le) (hBsub hxy.2).le
          _ = _ := by
            rw [← ENNReal.ofReal_add hr.le hr.le]
            congr 1
            ring
      rw [pow_two, mul_assoc]
      exact mul_le_mul' hd le_rfl
    _ = ENNReal.ofReal (2 * r) * ∫⁻ xy in A ×ˢ B, riemannianEDist I xy.1 xy.2 *
        (∫⁻ t in Icc (0 : ℝ) 1, e (minJoin g hEnorm xy.1 xy.2 t))
        ∂((riemannianVolumeMeasure I M g).prod (riemannianVolumeMeasure I M g)) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := (mul_le_mul' le_rfl hb).trans_eq (by ring)

end
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
