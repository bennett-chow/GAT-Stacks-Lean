/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.SmoothRiesz
import DifferentialGeometry.Analysis.Elliptic.WeakLaplacian
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-! Actual regular measures representing lower-bounded scalar Laplacians. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Integral.L2 Integral.Measure Integral.DivergenceTheorem
  Geometry.Operator Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [SigmaCompactSpace M] in
private theorem laplacian_smul_smooth (g : SmoothRiemannianMetric I M)
    (c : ℝ) (φ : C^∞⟮I, M; ℝ⟯) (x : M) :
    ΔG g (c • φ) x = c * ΔG g φ x := by
  have hc : ContMDiff I 𝓘(ℝ, ℝ) ∞ (c • (φ : M → ℝ)) :=
    (contMDiff_const.mul φ.contMDiff :
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => c * φ x))
  change ΔG g ⟨c • (φ : M → ℝ), hc⟩ x = _
  rw [← laplacian_levi_eq g hc x,
    laplacian_const_smul (LeviCivita g) g c (φ.contMDiff.mdifferentiable (by simp))
      ((gradientFun_contMDiffAt g φ.contMDiff.contMDiffAt).mdifferentiableAt (by simp))]
  congr 1
  exact laplacian_levi_eq g φ.contMDiff x

private def laplacianPairing (g : SmoothRiemannianMetric I M) {u b : M → ℝ}
    (hu : Continuous u) (hb : Continuous b) :
    compactlySupportedSmoothFunctions I M →ₗ[ℝ] ℝ := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hJ (φ : C^∞⟮I, M; ℝ⟯) (hφ : HasCompactSupport (φ : M → ℝ)) :
      Integrable (fun x => u x * ΔG g φ x) μ :=
    (hu.mul (Δ_g_contMDiff g φ).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_divergence_g g (hasCompactSupport_grad_g g φ hφ)).mul_left
  have hB (φ : C^∞⟮I, M; ℝ⟯) (hφ : HasCompactSupport (φ : M → ℝ)) :
      Integrable (fun x => b x * φ x) μ :=
    (hb.mul φ.contMDiff.continuous).integrable_of_hasCompactSupport hφ.mul_left
  have hI (φ : compactlySupportedSmoothFunctions I M) :
      Integrable (fun x => u x * ΔG g φ.1 x + b x * φ.1 x) μ :=
    (hJ φ.1 φ.2).add (hB φ.1 φ.2)
  exact
    (show compactlySupportedSmoothFunctions I M →ₗ[ℝ] ℝ from
    { toFun := fun φ => ∫ x, u x * ΔG g φ.1 x + b x * φ.1 x ∂μ
      map_add' := by
        intro φ ψ
        have hid : (fun x => u x * ΔG g (φ + ψ).1 x + b x * (φ + ψ).1 x) =
            (fun x => u x * ΔG g φ.1 x + b x * φ.1 x) +
            (fun x => u x * ΔG g ψ.1 x + b x * ψ.1 x) := by
          funext x
          change u x * ΔG g (φ.1 + ψ.1) x + b x * (φ.1 x + ψ.1 x) = _
          rw [Δ_g_add]
          change u x * (_ + _) + b x * (_ + _) =
            (u x * _ + b x * _) + (u x * _ + b x * _)
          ring
        rw [hid]
        exact integral_add (hI φ) (hI ψ)
      map_smul' := by
        intro c φ
        have hid : (fun x => u x * ΔG g (c • φ).1 x + b x * (c • φ).1 x) =
            fun x => c * (u x * ΔG g φ.1 x + b x * φ.1 x) := by
          funext x
          change u x * ΔG g (c • φ.1) x + b x * (c * φ.1 x) = _
          rw [laplacian_smul_smooth]
          ring
        rw [hid, integral_const_mul]
        rfl })

/-- A continuous function with a continuous distributional lower Laplacian bound
has an actual nonnegative regular correction measure. The manifold need not be
compact and the measure need not have finite total mass. -/
theorem exists_regular_measure_of_laplacian_lower_bound
    (g : SmoothRiemannianMetric I M) {u b : M → ℝ}
    (hu : Continuous u) (hb : Continuous b)
    (hweak : IsLaplacianLEDistributionalOn g (fun x => -u x) b univ) :
    ∃ ν : Measure M, ν.Regular ∧ IsFiniteMeasureOnCompacts ν ∧
      ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
        (∫ x, u x * ΔG g φ x ∂riemannianVolumeMeasure I M g) +
          (∫ x, b x * φ x ∂riemannianVolumeMeasure I M g) = ∫ x, φ x ∂ν := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hJ (φ : C^∞⟮I, M; ℝ⟯) (hφ : HasCompactSupport (φ : M → ℝ)) :
      Integrable (fun x => u x * ΔG g φ x) μ :=
    (hu.mul (Δ_g_contMDiff g φ).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_divergence_g g (hasCompactSupport_grad_g g φ hφ)).mul_left
  have hB (φ : C^∞⟮I, M; ℝ⟯) (hφ : HasCompactSupport (φ : M → ℝ)) :
      Integrable (fun x => b x * φ x) μ :=
    (hb.mul φ.contMDiff.continuous).integrable_of_hasCompactSupport hφ.mul_left
  let L := laplacianPairing g hu hb
  have hL (φ : compactlySupportedSmoothFunctions I M) (hφ : ∀ x, 0 ≤ φ.1 x) : 0 ≤ L φ := by
    have hh := hweak.test_le φ.1 φ.2 (subset_univ _) hφ
    simp only [neg_mul, integral_neg] at hh
    change 0 ≤ ∫ x, u x * ΔG g φ.1 x + b x * φ.1 x ∂μ
    rw [integral_add (hJ φ.1 φ.2) (hB φ.1 φ.2)]
    linarith
  obtain ⟨ν, hνr, hνf, hν⟩ := exists_regular_measure_of_positive_smooth_functional L hL
  refine ⟨ν, hνr, hνf, ?_⟩
  intro φ hφ
  have hh := hν ⟨φ, hφ⟩
  change (∫ x, φ x ∂ν) = ∫ x, u x * ΔG g φ x + b x * φ x ∂μ at hh
  rw [integral_add (hJ φ hφ) (hB φ hφ)] at hh
  exact hh.symm

/-- Localization of a lower-bounded Laplacian produces an actual regular
measure from every nonnegative compact smooth cutoff inside the original domain.
Only the Laplacian of the product test is used, so no derivative of the continuous
function is postulated. -/
theorem exists_regular_measure_of_local_laplacian_lower_bound
    (g : SmoothRiemannianMetric I M) {u b : M → ℝ}
    (hu : Continuous u) (hb : Continuous b) {U : Set M}
    (hweak : IsLaplacianLEDistributionalOn g (fun x => -u x) b U)
    (η : C^∞⟮I, M; ℝ⟯) (hηc : HasCompactSupport (η : M → ℝ))
    (hηU : tsupport (η : M → ℝ) ⊆ U) (hη0 : ∀ x, 0 ≤ η x) :
    ∃ ν : Measure M, ν.Regular ∧ IsFiniteMeasureOnCompacts ν ∧
      ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
        (∫ x, u x * ΔG g (η * φ) x ∂riemannianVolumeMeasure I M g) +
          (∫ x, b x * (η * φ) x ∂riemannianVolumeMeasure I M g) = ∫ x, φ x ∂ν := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let A : compactlySupportedSmoothFunctions I M →ₗ[ℝ]
      compactlySupportedSmoothFunctions I M :=
    { toFun := fun φ => ⟨η * φ.1, by
        change HasCompactSupport ((η : M → ℝ) * (φ.1 : M → ℝ))
        exact hηc.mul_right⟩
      map_add' := by intro φ ψ; apply Subtype.ext; ext x; exact mul_add _ _ _
      map_smul' := by intro c φ; apply Subtype.ext; ext x; change _ * (c * _) = c * (_ * _); ring }
  let L := (laplacianPairing g hu hb).comp A
  have hid (φ : C^∞⟮I, M; ℝ⟯) (hφc : HasCompactSupport (φ : M → ℝ)) :
      L ⟨φ, hφc⟩ = (∫ x, u x * ΔG g (η * φ) x ∂μ) +
        ∫ x, b x * (η * φ) x ∂μ := by
    change (∫ x, u x * ΔG g (η * φ) x + b x * (η * φ) x ∂μ) = _
    have hc : HasCompactSupport ((η * φ : C^∞⟮I, M; ℝ⟯) : M → ℝ) := hηc.mul_right
    have hJ : Integrable (fun x => u x * ΔG g (η * φ) x) μ :=
      (hu.mul (Δ_g_contMDiff g (η * φ)).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_divergence_g g (hasCompactSupport_grad_g g (η * φ) hc)).mul_left
    have hB : Integrable (fun x => b x * (η * φ) x) μ :=
      (hb.mul (η * φ).contMDiff.continuous).integrable_of_hasCompactSupport hc.mul_left
    exact integral_add hJ hB
  have hL (φ : compactlySupportedSmoothFunctions I M) (hφ : ∀ x, 0 ≤ φ.1 x) :
      0 ≤ L φ := by
    have hc : HasCompactSupport ((η * φ.1 : C^∞⟮I, M; ℝ⟯) : M → ℝ) := hηc.mul_right
    have hs : tsupport ((η * φ.1 : C^∞⟮I, M; ℝ⟯) : M → ℝ) ⊆ U :=
      tsupport_mul_subset_left.trans hηU
    have hh := hweak.test_le (η * φ.1) hc hs (fun x => mul_nonneg (hη0 x) (hφ x))
    rw [hid φ.1 φ.2]
    simp only [neg_mul, integral_neg] at hh
    linarith
  obtain ⟨ν, hνr, hνf, hν⟩ := exists_regular_measure_of_positive_smooth_functional L hL
  refine ⟨ν, hνr, hνf, ?_⟩
  intro φ hφ
  exact (hν ⟨φ, hφ⟩).trans (hid φ hφ) |>.symm

end DifferentialGeometry
