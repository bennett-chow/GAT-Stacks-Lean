/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Integration.LocalGreenCompactTest

/-! Actual local harmonic functions annihilate compact smooth Laplacian tests. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A harmonic function on an arbitrary open domain has the actual distributional
identity for every compact smooth test in that domain. No global L2 hypothesis
or smoothness outside the domain is imposed. -/
theorem integrable_mul_laplacian_test_and_eq_zero_of_harmonic
    (g : SmoothRiemannianMetric I M) {u φ : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) :
    Integrable (fun x => u x * laplacian (LeviCivita g) g φ x)
      (riemannianVolumeMeasure I M g) ∧
    (∫ x, u x * laplacian (LeviCivita g) g φ x ∂riemannianVolumeMeasure I M g) = 0 := by
  obtain ⟨F, hF, hFeq⟩ := exists_contMDiff_eq_near_closed_of_contMDiffOn
    (isClosed_tsupport φ) hU hφU hu
  have hzero (x : M) (hx : x ∉ tsupport φ) : laplacian (LeviCivita g) g φ x = 0 := by
    rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g hφ.contMDiffAt
      contMDiffAt_const (notMem_tsupport_iff_eventuallyEq.mp hx), laplacian_const]
  have hright (x : M) : F x * ΔG g ⟨φ, hφ⟩ x =
      u x * laplacian (LeviCivita g) g φ x := by
    rw [← laplacian_levi_eq g hφ x]
    by_cases hx : x ∈ tsupport φ
    · rw [(hFeq x hx).self_of_nhds]
    · rw [hzero x hx, mul_zero, mul_zero]
  have hleft (x : M) : φ x * ΔG g ⟨F, hF⟩ x = 0 := by
    by_cases hx : x ∈ tsupport φ
    · rw [← laplacian_levi_eq g hF x,
        laplacian_congr_of_eventuallyEq (LeviCivita g) g hF.contMDiffAt
          (hu.contMDiffAt (hU.mem_nhds (hφU hx))) (hFeq x hx), hharm x (hφU hx), mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hΔc : HasCompactSupport (ΔG g ⟨φ, hφ⟩) :=
    hasCompactSupport_divergence_g g (hasCompactSupport_grad_g g ⟨φ, hφ⟩ hφc)
  have hi : Integrable (fun x => F x * ΔG g ⟨φ, hφ⟩ x) μ :=
    (hF.continuous.mul (Δ_g_contMDiff g ⟨φ, hφ⟩).continuous).integrable_of_hasCompactSupport
      hΔc.mul_left
  refine ⟨hi.congr (Eventually.of_forall hright), ?_⟩
  have hsym := integral_test_laplacian_eq_integral_laplacian_test_sub_const g hF hφ hφc 0
  simp only [sub_zero, mul_comm (ΔG g ⟨φ, hφ⟩ _) (F _), hright, hleft, integral_zero] at hsym
  exact hsym.symm
end DifferentialGeometry
