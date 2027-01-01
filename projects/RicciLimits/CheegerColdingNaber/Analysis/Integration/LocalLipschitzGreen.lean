/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Integration.LipschitzGreen
import CheegerColdingNaber.Geometry.Manifold.SmoothLocalExtension
import CheegerColdingNaber.Geometry.Metric.GradientGramDerivative
import CheegerColdingNaber.Analysis.Integration.GreenCentered
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-! Compact Lipschitz-test Green identity with smoothness only on the actual open domain. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual compact Lipschitz-test gradient pairing is integrable and satisfies Green's
identity when the function is smooth only on the test's open neighborhood. -/
theorem integrable_inner_gradFun_and_local_lipschitz_green
    (g : SmoothRiemannianMetric I M) {u φ : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    {L : ℝ≥0}
    (hφ : ∀ x y, edist (φ x) (φ y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) :
    Integrable (fun x => g.inner x (gradFun g u x) (gradFun g φ x))
      (riemannianVolumeMeasure I M g) ∧
    (∫ x, g.inner x (gradFun g u x) (gradFun g φ x) ∂riemannianVolumeMeasure I M g) =
      -∫ x, φ x * laplacian (LeviCivita g) g u x ∂riemannianVolumeMeasure I M g := by
  obtain ⟨F, hF, hFeq⟩ := exists_contMDiff_eq_near_closed_of_contMDiffOn
    (isClosed_tsupport φ) hU hφU hu
  have hgrad (x : M) (hx : x ∈ tsupport φ) : gradFun g F x = gradFun g u x := by
    simp only [gradFun_def]
    rw [(hFeq x hx).mfderiv_eq]
    rfl
  have hzero (x : M) (hx : x ∉ tsupport φ) : gradFun g φ x = 0 :=
    gradFun_eq_zero_of_eventuallyEq_zero g (notMem_tsupport_iff_eventuallyEq.mp hx)
  have hpair (x : M) : g.inner x (gradFun g F x) (gradFun g φ x) =
      g.inner x (gradFun g u x) (gradFun g φ x) := by
    by_cases hx : x ∈ tsupport φ
    · rw [hgrad x hx]
    · rw [hzero x hx, map_zero, map_zero]
  have hright (x : M) : φ x * ΔG g ⟨F, hF⟩ x =
      φ x * laplacian (LeviCivita g) g u x := by
    by_cases hx : x ∈ tsupport φ
    · rw [← laplacian_levi_eq g hF x,
        laplacian_congr_of_eventuallyEq (LeviCivita g) g hF.contMDiffAt
          (hu.contMDiffAt (hU.mem_nhds (hφU hx))) (hFeq x hx)]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  obtain ⟨hi, heq⟩ := integral_inner_gradFun_eq_neg_integral_lipschitz_test_laplacian
    g hF hφ hφc
  have hs (x : M) : g.inner x (gradFun g φ x) (gradFun g F x) =
      g.inner x (gradFun g u x) (gradFun g φ x) := by
    rw [g.symm x (gradFun g φ x) (gradFun g F x), hpair x]
  refine ⟨hi.congr (Eventually.of_forall hs), ?_⟩
  simpa only [hs, hright] using heq
end DifferentialGeometry
