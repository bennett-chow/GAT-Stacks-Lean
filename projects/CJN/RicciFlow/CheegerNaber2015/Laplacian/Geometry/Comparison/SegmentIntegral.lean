/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/

import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.MinimizingReversal
import RicciFlow.CheegerNaber2015.Laplacian.MeasureTheory.IntervalDilation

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

/-- Actual arc-length-weighted segment integrals are jointly almost-everywhere
measurable in their endpoint pair. -/
theorem aemeasurable_lintegral_minJoin_Icc
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (e : M → ℝ≥0∞) (he : Measurable e) (a b : ℝ) :
    AEMeasurable (fun pq : M × M => riemannianEDist I pq.1 pq.2 *
      (∫⁻ t in Icc a b, e (minJoin g hEnorm pq.1 pq.2 t)))
      ((Integral.Measure.riemannianVolumeMeasure I M g).prod
        (Integral.Measure.riemannianVolumeMeasure I M g)) := by
  let : SecondCountableTopology M := by
    let : SecondCountableTopology H := I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact H M
  have hc : Continuous (fun pq : M × M => riemannianEDist I pq.1 pq.2) := by
    let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (M := M) I
    let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
    exact continuous_fst.edist continuous_snd
  have hm := he.comp_aemeasurable (aemeasurable_minJoin g hEnorm)
  have hmr := hm.mono_measure (Measure.prod_mono le_rfl
    (Measure.restrict_le_self (s := Icc a b)))
  exact hc.measurable.aemeasurable.mul hmr.lintegral_prod_right'

/-- A single product-volume null set suffices for the full segment integral
to be bounded by the two endpoint half-segment integrals. -/
theorem ae_lintegral_minJoin_le_half_add_half
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (e : M → ℝ≥0∞) (he : Measurable e) :
    ∀ᵐ pq ∂((Integral.Measure.riemannianVolumeMeasure I M g).prod
      (Integral.Measure.riemannianVolumeMeasure I M g)),
      riemannianEDist I pq.1 pq.2 * (∫⁻ t in Icc (0 : ℝ) 1, e (minJoin g hEnorm pq.1 pq.2 t)) ≤
        riemannianEDist I pq.1 pq.2 *
          (∫⁻ t in Icc (1 / 2 : ℝ) 1, e (minJoin g hEnorm pq.1 pq.2 t)) +
        riemannianEDist I pq.2 pq.1 *
          (∫⁻ t in Icc (1 / 2 : ℝ) 1, e (minJoin g hEnorm pq.2 pq.1 t)) := by
  filter_upwards [ae_minJoin_reverse g hEnorm] with pq hpq
  have hf : Measurable (fun t : ℝ => e (minJoin g hEnorm pq.1 pq.2 t)) :=
    he.comp (minJoin_cont g hEnorm pq.1 pq.2).measurable
  have hsplit : Icc (0 : ℝ) 1 = Icc (0 : ℝ) (1 / 2) ∪ Icc (1 / 2 : ℝ) 1 := by
    ext t
    simp only [mem_Icc, mem_union]
    constructor
    · intro ht
      by_cases h : t ≤ 1 / 2
      · exact Or.inl ⟨ht.1, h⟩
      · exact Or.inr ⟨(lt_of_not_ge h).le, ht.2⟩
    · rintro (h | h) <;> constructor <;> linarith [h.1, h.2]
  have hleft : (∫⁻ t in Icc (0 : ℝ) (1 / 2), e (minJoin g hEnorm pq.1 pq.2 t)) =
      ∫⁻ t in Icc (1 / 2 : ℝ) 1, e (minJoin g hEnorm pq.2 pq.1 t) := by
    rw [Real.setLIntegral_one_sub_half _ hf]
    apply setLIntegral_congr_fun measurableSet_Icc
    intro t _
    dsimp only
    rw [hpq, sub_sub_cancel]
  calc
    _ ≤ riemannianEDist I pq.1 pq.2 *
        ((∫⁻ t in Icc (0 : ℝ) (1 / 2), e (minJoin g hEnorm pq.1 pq.2 t)) +
          ∫⁻ t in Icc (1 / 2 : ℝ) 1, e (minJoin g hEnorm pq.1 pq.2 t)) := by
      rw [hsplit]
      exact mul_le_mul' le_rfl (lintegral_union_le _ _ _)
    _ = _ := by rw [hleft, mul_add, riemannianEDist_comm (x := pq.1) (y := pq.2), add_comm]

end
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
