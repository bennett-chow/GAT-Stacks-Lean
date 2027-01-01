/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.GreenCompactTest
import DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lipschitz.Basic

/-! Green's identity for compact intrinsic Lipschitz test functions. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator Integral.Measure Integral.DivergenceTheorem Analysis.Sobolev.IntrinsicLp
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A compact intrinsic Lipschitz test has an integrable gradient pairing and
satisfies Green's identity against any smooth function. The ambient manifold
need not be compact, and the test need not be smooth. -/
theorem integral_inner_gradFun_eq_neg_integral_lipschitz_test_laplacian
    (g : SmoothRiemannianMetric I M) {u φ : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) {L : ℝ≥0}
    (hφ : ∀ x y, edist (φ x) (φ y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hφc : HasCompactSupport φ) :
    Integrable (fun x => g.inner x (gradFun g φ x) (gradFun g u x))
      (riemannianVolumeMeasure I M g) ∧
    (∫ x, g.inner x (gradFun g φ x) (gradFun g u x) ∂riemannianVolumeMeasure I M g) =
      -∫ x, φ x * ΔG g ⟨u, hu⟩ x ∂riemannianVolumeMeasure I M g := by
  obtain ⟨χ, hχ, hχc, hχone⟩ := Analysis.exists_bump_nhds (I := I) hφc
  let V := gradG g (show C^∞⟮I, M; ℝ⟯ from ⟨u, hu⟩)
  let X := smoothSmul χ hχ V
  have hXc : HasCompactSupport X := by
    change HasCompactSupport (fun x => χ x • V x)
    exact hχc.smul_right
  have hh :=
    integrable_tangentSectionAction_and_integral_eq_neg_integral_smul_divergence_of_lipschitz
    g X hXc hφ
  have hχat {x : M} (hx : x ∈ tsupport φ) : χ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
    hχone.filter_mono (nhds_le_nhdsSet hx)
  have hact (x : M) : tangentSectionAction X φ x =
      g.inner x (gradFun g φ x) (gradFun g u x) := by
    by_cases hx : x ∈ tsupport φ
    · change mfderiv I 𝓘(ℝ, ℝ) φ x (χ x • gradFun g u x) = _
      rw [(hχat hx).self_of_nhds, one_smul, inner_gradFun]
    · have hzero : mfderiv I 𝓘(ℝ, ℝ) φ x = 0 := by
        have heq : φ =ᶠ[𝓝 x] (fun _ : M => (0 : ℝ)) :=
          notMem_tsupport_iff_eventuallyEq.mp hx
        rw [heq.mfderiv_eq, mfderiv_const]
        rfl
      rw [tangentSectionAction_def, inner_gradFun, hzero]
      rfl
  have hright (x : M) : φ x * divergenceG g X x = φ x * ΔG g ⟨u, hu⟩ x := by
    by_cases hx : x ∈ tsupport φ
    · have hdχ : mfderiv I 𝓘(ℝ, ℝ) χ x = 0 := by
        rw [(hχat hx).mfderiv_eq, mfderiv_const]
        rfl
      dsimp only [X]
      rw [divergence_g_smoothSmul, tangentSectionAction_def, hdχ,
        (hχat hx).self_of_nhds]
      change φ x * (1 * divergenceG g V x + 0) = _
      rw [one_mul, add_zero]
      rfl
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  refine ⟨?_, ?_⟩
  · exact hh.1.congr (Eventually.of_forall hact)
  · simpa only [hact, hright] using hh.2

end DifferentialGeometry
