/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.LinearAlgebra.DeterminantIntegral
import CheegerColdingNaber.Geometry.Metric.GradientGramDerivative
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion

/-! Integral Gram determinant error from actual local gradient entry errors. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The constant is independent of the metric, maps and domain. Local smoothness
supplies all integrability; no pointwise nonsingularity is required. -/
theorem exists_nonneg_integral_gradient_gram_det_error_le_entries
    (k : ℕ) {L : ℝ} (hL0 : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : SmoothRiemannianMetric I M) (u : Fin k → M → ℝ)
      {U : Set M}, IsOpen U → (∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U) →
      ∀ {K : Set M}, IsCompact K → K ⊆ U →
      (∀ x ∈ K, ∀ a, Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ L) →
      (∫ x in K, |Matrix.det (Matrix.of fun a b : Fin k =>
        g.inner x (gradFun g (u a) x) (gradFun g (u b) x)) - 1|
        ∂riemannianVolumeMeasure I M g) ≤
        C * ∑ a, ∑ b, ∫ x in K,
          |g.inner x (gradFun g (u a) x) (gradFun g (u b) x) - if a = b then 1 else 0|
          ∂riemannianVolumeMeasure I M g := by
  obtain ⟨C, hC, hdet⟩ := Matrix.exists_nonneg_integral_det_sub_one_le_entries k
    (le_max_left (1 : ℝ) (L ^ 2))
  refine ⟨C, hC, fun g u {U} hU hu {K} hK hKU hL => ?_⟩
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let A (x : M) : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.of fun a b => g.inner x (gradFun g (u a) x) (gradFun g (u b) x)
  have hc (a b : Fin k) : ContinuousOn (fun x => A x a b) K :=
    (contMDiffOn_inner_gradFun g hU (hu a) (hu b)).continuousOn.mono hKU
  have hAc : ContinuousOn A K :=
    continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => hc a b
  apply hdet (μ.restrict K) A
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    intro a b
    apply (abs_inner_le_sqrt_mul_sqrt g x _ _).trans
    calc
      _ ≤ L * L := mul_le_mul (hL x hx a) (hL x hx b) (Real.sqrt_nonneg _) hL0
      _ ≤ max 1 (L ^ 2) := by simpa only [← pow_two] using le_max_right (1 : ℝ) (L ^ 2)
  · have hd := (continuous_id.matrix_det :
        Continuous (fun B : Matrix (Fin k) (Fin k) ℝ => B.det)).comp_continuousOn hAc
    exact (hd.sub continuousOn_const).abs.integrableOn_compact hK
  · intro a b
    exact ((hc a b).sub continuousOn_const).abs.integrableOn_compact hK
end DifferentialGeometry
