/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.LinearAlgebra.DeterminantIntegral
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative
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
universe u

/-- One constant works for every manifold with the given model, metric, maps
and domain. It is chosen from the matrix theorem using only k and L; local
smoothness supplies all integrability and no rank assumption is used. -/
theorem exists_nonneg_integral_gradient_gram_det_error_le_entries_uniform
    (k : ℕ) {L : ℝ} (hL0 : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
      (g : SmoothRiemannianMetric I M) (u : Fin k → M → ℝ)
      {U : Set M}, IsOpen U → (∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U) →
      ∀ {K : Set M}, IsCompact K → K ⊆ U →
      (∀ x ∈ K, ∀ a, Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ L) →
      letI : MeasurableSpace M := borel M
      (∫ x in K, |Matrix.det (Matrix.of fun a b : Fin k =>
        g.inner x (gradFun g (u a) x) (gradFun g (u b) x)) - 1|
        ∂riemannianVolumeMeasure I M g) ≤
        C * ∑ a, ∑ b, ∫ x in K,
          |g.inner x (gradFun g (u a) x) (gradFun g (u b) x) - if a = b then 1 else 0|
          ∂riemannianVolumeMeasure I M g := by
  obtain ⟨C, hC, hdet⟩ := Matrix.exists_nonneg_integral_det_sub_one_le_entries k
    (le_max_left (1 : ℝ) (L ^ 2))
  refine ⟨C, hC, fun M _ _ _ _ _ g u {U} hU hu {K} hK hKU hL => ?_⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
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
