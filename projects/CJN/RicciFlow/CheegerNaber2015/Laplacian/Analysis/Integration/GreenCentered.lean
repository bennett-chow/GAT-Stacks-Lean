/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.GreenCompactTest

/-! Compact-test Green identity with arbitrary scalar centering. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Integral.Measure Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Compact-test Green identity with an arbitrary constant subtracted from the
function on the Laplacian-test side. No global integrability of that function is needed. -/
theorem integral_test_laplacian_eq_integral_laplacian_test_sub_const
    (g : SmoothRiemannianMetric I M) {u φ : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hφc : HasCompactSupport φ) (c : ℝ) :
    (∫ x, φ x * ΔG g ⟨u, hu⟩ x ∂riemannianVolumeMeasure I M g) =
      ∫ x, ΔG g ⟨φ, hφ⟩ x * (u x - c) ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hΔφc : HasCompactSupport (ΔG g ⟨φ, hφ⟩) :=
    hasCompactSupport_divergence_g g (hasCompactSupport_grad_g g ⟨φ, hφ⟩ hφc)
  have hleft : Integrable (fun x => φ x * ΔG g ⟨u, hu⟩ x) μ :=
    (hφ.continuous.mul (Δ_g_contMDiff g ⟨u, hu⟩).continuous).integrable_of_hasCompactSupport
      hφc.mul_right
  have hright : Integrable (fun x => u x * ΔG g ⟨φ, hφ⟩ x) μ :=
    (hu.continuous.mul (Δ_g_contMDiff g ⟨φ, hφ⟩).continuous).integrable_of_hasCompactSupport
      hΔφc.mul_left
  have hΔint : Integrable (ΔG g ⟨φ, hφ⟩) μ :=
    (Δ_g_contMDiff g ⟨φ, hφ⟩).continuous.integrable_of_hasCompactSupport hΔφc
  have hzero : (∫ x, ΔG g ⟨φ, hφ⟩ x ∂μ) = 0 := by
    have hh := green_first_integral_inner_grad_eq_neg_integral_smul_laplacian g
      (contMDiff_const (c := (1 : ℝ))) hφ hφc
    change (∫ x, g.inner x (gradFun g (fun _ : M => (1 : ℝ)) x) (gradFun g φ x)
      ∂riemannianVolumeMeasure I M g) = -∫ x, 1 * ΔG g ⟨φ, hφ⟩ x
        ∂riemannianVolumeMeasure I M g at hh
    simp only [Geometry.Operator.gradFun_const, map_zero, _root_.zero_apply,
      integral_zero, one_mul] at hh
    exact neg_eq_zero.mp hh.symm
  have hsecond := green_second_identity_of_hasCompactSupport g hφ hu (Or.inl hφc)
  rw [integral_sub hleft hright, sub_eq_zero] at hsecond
  calc
    _ = ∫ x, u x * ΔG g ⟨φ, hφ⟩ x ∂μ := hsecond
    _ = ∫ x, ΔG g ⟨φ, hφ⟩ x * (u x - c) ∂μ := by
      simp_rw [mul_sub]
      rw [integral_sub (by simpa only [mul_comm] using hright) (hΔint.mul_const c),
        integral_mul_const, hzero, zero_mul, sub_zero]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => mul_comm _ _


end DifferentialGeometry
