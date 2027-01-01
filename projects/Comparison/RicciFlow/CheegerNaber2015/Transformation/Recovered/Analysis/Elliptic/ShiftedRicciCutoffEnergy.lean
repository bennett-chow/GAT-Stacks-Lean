/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.BochnerEnergy
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Manifold.SmoothLocalExtension
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.HessianIntegrability
import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.TensorFormula
import DifferentialGeometry.Geometry.Comparison.Volume.LocalRicci

/-! Cutoff shifted-Ricci energy from actual harmonic gradient oscillation. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.Measure Integral.DivergenceTheorem Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The shifted Ricci diagonal has an actual integrable cutoff energy controlled
by gradient-energy oscillation and the shift. This upper estimate itself needs
no Ricci bound; a lower bound will supply its nonnegativity in applications. -/
theorem integral_cutoff_shifted_ricci_le_of_harmonic [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) {u φ : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hφc : HasCompactSupport φ) (hφ0 : ∀ x, 0 ≤ φ x)
    {U : Set M} (hU : IsOpen U) (hφU : tsupport φ ⊆ U)
    (hharm : ∀ x ∈ U, ΔG g ⟨u, hu⟩ x = 0) {κ : ℝ}
    (c : ℝ) :
    Integrable (fun x => φ x * (ricciTensor g x (gradFun g u x) (gradFun g u x) +
      κ * normGradSqFun g u x)) (riemannianVolumeMeasure I M g) ∧
    (∫ x, φ x * (ricciTensor g x (gradFun g u x) (gradFun g u x) +
      κ * normGradSqFun g u x) ∂riemannianVolumeMeasure I M g) ≤
      (1 / 2 : ℝ) * (∫ x, |ΔG g ⟨φ, hφ⟩ x| *
        |g.inner x (gradFun g u x) (gradFun g u x) - c|
          ∂riemannianVolumeMeasure I M g) +
      κ * (∫ x, φ x * g.inner x (gradFun g u x) (gradFun g u x)
        ∂riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let e := normGradSqFun g u
  have he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e := normGradSqFun_contMDiff g hu
  let Q := fun x => ricciTensor g x (gradFun g u x) (gradFun g u x) + κ * e x
  have hRicSmooth := ricciTensor_pairing_contMDiff g
    (gradFun_contMDiff_total_section g hu) (gradFun_contMDiff_total_section g hu)
  have hQφ : Integrable (fun x => φ x * Q x) μ :=
    (hφ.continuous.mul
      (hRicSmooth.continuous.add
        (continuous_const.mul he.continuous))).integrable_of_hasCompactSupport
        hφc.mul_right
  have hEφ : Integrable (fun x => φ x * e x) μ :=
    (hφ.continuous.mul he.continuous).integrable_of_hasCompactSupport hφc.mul_right
  have hΔφ : Integrable (fun x => φ x * ΔG g ⟨e, he⟩ x) μ :=
    (hφ.continuous.mul (Δ_g_contMDiff g ⟨e, he⟩).continuous).integrable_of_hasCompactSupport
      hφc.mul_right
  have hpoint (x : M) : φ x * Q x ≤
      (1 / 2 : ℝ) * (φ x * ΔG g ⟨e, he⟩ x) + κ * (φ x * e x) := by
    by_cases hx : x ∈ tsupport φ
    · have hgrad : gradFun g (ΔG g ⟨u, hu⟩) x = 0 :=
        gradFun_eq_zero_of_eventuallyEq_zero g (by
          filter_upwards [hU.mem_nhds (hφU hx)] with y hy
          exact hharm y hy)
      have hb := bochner_pointwise_concrete_metric g hu x
      rw [hgrad, map_zero, mul_zero, add_zero] at hb
      have hH := chartHessFrobeniusSq_nonneg g hu x
      have hi : Q x ≤ (1 / 2 : ℝ) * ΔG g ⟨e, he⟩ x + κ * e x := by
        dsimp only [Q]
        change ΔG g ⟨e, he⟩ x = _ at hb
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hi (hφ0 x)]
    · have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp only [hz, zero_mul, mul_zero, add_zero, le_refl]
  have hΔφc : HasCompactSupport (ΔG g ⟨φ, hφ⟩) :=
    hasCompactSupport_divergence_g g (hasCompactSupport_grad_g g ⟨φ, hφ⟩ hφc)
  have hcenter : Integrable (fun x => ΔG g ⟨φ, hφ⟩ x * (e x - c)) μ :=
    ((Δ_g_contMDiff g ⟨φ, hφ⟩).continuous.mul
      (he.continuous.sub continuous_const)).integrable_of_hasCompactSupport hΔφc.mul_right
  have habs : Integrable (fun x => |ΔG g ⟨φ, hφ⟩ x| * |e x - c|) μ := by
    simpa only [abs_mul] using hcenter.abs
  have hcentle : (∫ x, ΔG g ⟨φ, hφ⟩ x * (e x - c) ∂μ) ≤
      ∫ x, |ΔG g ⟨φ, hφ⟩ x| * |e x - c| ∂μ := by
    apply integral_mono hcenter habs
    intro x
    change ΔG g ⟨φ, hφ⟩ x * (e x - c) ≤ |ΔG g ⟨φ, hφ⟩ x| * |e x - c|
    simpa only [abs_mul] using le_abs_self (ΔG g ⟨φ, hφ⟩ x * (e x - c))
  refine ⟨hQφ, ?_⟩
  change _ ≤ (1 / 2 : ℝ) * (∫ x, |ΔG g ⟨φ, hφ⟩ x| * |e x - c| ∂μ) +
    κ * (∫ x, φ x * e x ∂μ)
  calc
    _ ≤ ∫ x, (1 / 2 : ℝ) * (φ x * ΔG g ⟨e, he⟩ x) + κ * (φ x * e x) ∂μ :=
      integral_mono hQφ ((hΔφ.const_mul _).add (hEφ.const_mul _)) hpoint
    _ = (1 / 2 : ℝ) * (∫ x, ΔG g ⟨φ, hφ⟩ x * (e x - c) ∂μ) +
        κ * (∫ x, φ x * e x ∂μ) := by
      rw [integral_add (hΔφ.const_mul _) (hEφ.const_mul _), integral_const_mul,
        integral_const_mul, integral_test_laplacian_eq_integral_laplacian_test_sub_const
          g he hφ hφc c]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hcentle
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)) le_rfl

end DifferentialGeometry
