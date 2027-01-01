/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.MixedHarmonicCutoffForcing

/-! Canonical conditional normalization of the original mixed harmonic forcing estimate. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ProbabilityTheory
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

/-- The actual conditional mixed-Laplacian integral is controlled by first-energy
oscillation and local gradient bounds, with the original relative volume ratio.
Positive finite masses and integrability are derived, not assumed as suppliers. -/
theorem integral_cond_abs_mixed_laplacian_le_of_harmonic_cutoff
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) {f h φ : M → ℝ} {S K U : Set M}
    (hS : MeasurableSet S) (hK : IsCompact K) (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U)
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφK : tsupport φ ⊆ K) (hKU : K ⊆ U)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) (hφone : EqOn φ (fun _ => 1) S)
    {D κ t : ℝ} (hD : 0 ≤ D) (hκ : 0 ≤ κ) (ht : 0 < t)
    (hΔ : ∀ x ∈ K, |ΔG g ⟨φ, hφ⟩ x| ≤ D)
    (hfh : ∀ x ∈ U, laplacian (LeviCivita g) g f x = 0)
    (hhh : ∀ x ∈ U, laplacian (LeviCivita g) g h x = 0)
    (hRic : ricciBoundedBelowOn g U (-κ)) (c Bf Bh : ℝ)
    (hfbound : ∀ x ∈ K, normGradSqFun g f x ≤ Bf)
    (hhbound : ∀ x ∈ K, normGradSqFun g h x ≤ Bh)
    (hS0 : riemannianVolumeMeasure I M g S ≠ 0) :
    let μ := riemannianVolumeMeasure I M g
    let L := fun x => |laplacian (LeviCivita g) g
      (fun y => g.inner y (gradFun g f y) (gradFun g h y)) x|
    Integrable L μ[|S] ∧ (∫ x, L x ∂μ[|S]) ≤ μ.real K / μ.real S *
      (D * t⁻¹ * (∫ x, |normGradSqFun g f x - c| ∂μ[|K]) +
        2 * κ * t⁻¹ * Bf + t * (D + 2 * κ) * Bh) + κ * (Bf + Bh) := by
  dsimp only
  let μ := riemannianVolumeMeasure I M g
  let L := fun x => |laplacian (LeviCivita g) g
    (fun y => g.inner y (gradFun g f y) (gradFun g h y)) x|
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hSK : S ⊆ K := by
    intro x hx
    apply hφK
    apply subset_tsupport φ
    change φ x ≠ 0
    rw [hφone hx]
    exact one_ne_zero
  have hK0 : μ K ≠ 0 := ne_of_gt ((pos_iff_ne_zero.mpr hS0).trans_le (measure_mono hSK))
  have hKfin : μ K ≠ ⊤ := hK.measure_lt_top.ne
  have hSfin : μ S ≠ ⊤ := ((measure_mono hSK).trans_lt hK.measure_lt_top).ne
  have hSr : (μ S).toReal ≠ 0 := (ENNReal.toReal_pos hS0 hSfin).ne'
  have hKr : (μ K).toReal ≠ 0 := (ENNReal.toReal_pos hK0 hKfin).ne'
  have hmean (A : Set M) (v : M → ℝ) :
      (∫ x, v x ∂μ[|A]) = (μ A).toReal⁻¹ * ∫ x in A, v x ∂μ := by
    simp only [ProbabilityTheory.cond, integral_smul_measure,
      ENNReal.toReal_inv, smul_eq_mul]
  have hb := integral_abs_mixed_laplacian_le_of_harmonic_cutoff g hS hK hU hf hh hφ
    hφK hKU hφ0 hφ1 hφone hD hκ ht hΔ hfh hhh hRic c Bf Bh hfbound hhbound
  have hint : Integrable L μ[|S] := by
    simpa only [ProbabilityTheory.cond, Measure.restrict_apply_univ] using hb.1.to_average
  refine ⟨hint, ?_⟩
  change (∫ x, L x ∂μ[|S]) ≤ μ.real K / μ.real S *
    (D * t⁻¹ * (∫ x, |normGradSqFun g f x - c| ∂μ[|K]) +
      2 * κ * t⁻¹ * Bf + t * (D + 2 * κ) * Bh) + κ * (Bf + Bh)
  simp only [hmean, Measure.real]
  calc
    _ ≤ (μ S).toReal⁻¹ *
        (D * t⁻¹ * (∫ x in K, |normGradSqFun g f x - c| ∂μ) +
          2 * κ * t⁻¹ * Bf * (μ K).toReal + t * (D + 2 * κ) * Bh * (μ K).toReal +
            κ * (Bf + Bh) * (μ S).toReal) :=
      mul_le_mul_of_nonneg_left hb.2 (inv_nonneg.mpr ENNReal.toReal_nonneg)
    _ = _ := by field_simp
end DifferentialGeometry
