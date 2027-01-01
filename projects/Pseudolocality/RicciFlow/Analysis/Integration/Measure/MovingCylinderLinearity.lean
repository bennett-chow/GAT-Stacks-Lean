/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.MovingCompactSetIntegral

/-! # Linearity of actual compact moving-cylinder integrals -/
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Integration.Measure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Joint continuity on the actual compact cylinder supplies all integrability
needed for splitting a weighted sum. Neither finiteness nor a differentiation
rule is an additional hypothesis. -/
theorem moving_cylinder_integral_add_const_mul
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b : ℝ} (hab : a ≤ b) (hg : LocallySmoothOn g (Icc a b))
    {K : Set M} (hK : IsCompact K) (u v : ℝ → M → ℝ) (C : ℝ)
    (hu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ K))
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ K)) :
    (∫ t in a..b, ∫ x in K, u t x + C * v t x ∂riemannianVolumeMeasure I M (g t)) =
      (∫ t in a..b, ∫ x in K, u t x ∂riemannianVolumeMeasure I M (g t)) +
        C * (∫ t in a..b, ∫ x in K, v t x ∂riemannianVolumeMeasure I M (g t)) := by
  have hcU := continuousOn_setIntegral_moving_volume_compact hg isCompact_Icc q hK hu
  have hcV := continuousOn_setIntegral_moving_volume_compact hg isCompact_Icc q hK hv
  have hiU := (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) hab).2
    hcU.integrableOn_Icc
  have hiV := (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) hab).2
    hcV.integrableOn_Icc
  calc
    _ = ∫ t in a..b, (∫ x in K, u t x ∂riemannianVolumeMeasure I M (g t)) +
        C * (∫ x in K, v t x ∂riemannianVolumeMeasure I M (g t)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc a b := by simpa only [uIcc_of_le hab] using ht
      let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g t)
      have hU : ContinuousOn (u t) K := hu.comp
        (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨ht', hx⟩)
      have hV : ContinuousOn (v t) K := hv.comp
        (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨ht', hx⟩)
      exact (integral_add (hU.integrableOn_compact hK)
        ((hV.integrableOn_compact hK).const_mul C)).trans
          (congrArg ((∫ x in K, u t x ∂riemannianVolumeMeasure I M (g t)) + ·)
            (integral_const_mul C (v t)))
    _ = _ := by rw [intervalIntegral.integral_add hiU (hiV.const_mul C),
      intervalIntegral.integral_const_mul]

end RicciFlow.Analysis.Integration.Measure
