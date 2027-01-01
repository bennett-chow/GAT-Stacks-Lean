/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LaplacianMeasure
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.GradientNormDistribution

/-! Actual regular measures representing lower-bounded scalar Laplacians. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Integral.L2 Integral.Measure Integral.DivergenceTheorem
  Geometry.Operator Geometry.Connection Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual harmonic-gradient length has Laplacian equal to a nonnegative
locally finite regular measure minus the Ricci-error density, including at zeros
of the gradient. -/
theorem exists_regular_measure_laplacian_gradient_norm_of_harmonic
    [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hharm : ∀ x, laplacian (LeviCivita g) g u x = 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : ricciBoundedBelowOn g univ (-κ)) :
    ∃ ν : Measure M, ν.Regular ∧ IsFiniteMeasureOnCompacts ν ∧
      ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
        (∫ x, Real.sqrt (normGradSqFun g u x) * ΔG g φ x
          ∂riemannianVolumeMeasure I M g) = (∫ x, φ x ∂ν) -
          κ * ∫ x, Real.sqrt (normGradSqFun g u x) * φ x ∂riemannianVolumeMeasure I M g := by
  have hq := (normGradSqFun_contMDiff g hu).continuous.sqrt
  have hw := neg_gradient_norm_isLaplacianLEDistributionalOn_of_harmonic
    g hu isOpen_univ (fun x _ => hharm x) hκ hRic
  obtain ⟨ν, hνr, hνf, hν⟩ := exists_regular_measure_of_laplacian_lower_bound g hq
    (continuous_const.mul hq) hw
  refine ⟨ν, hνr, hνf, ?_⟩
  intro φ hφ
  have hh := hν φ hφ
  change (∫ x, Real.sqrt (normGradSqFun g u x) * ΔG g φ x
    ∂riemannianVolumeMeasure I M g) + (∫ x, (κ * Real.sqrt (normGradSqFun g u x)) * φ x
    ∂riemannianVolumeMeasure I M g) = ∫ x, φ x ∂ν at hh
  simp only [mul_assoc, integral_const_mul] at hh
  linarith

/-- On an arbitrary open harmonic domain, every actual nonnegative smooth
compact cutoff localizes the gradient-length Laplacian to a regular measure.
Only local smoothness of the original function is required. -/
theorem exists_local_regular_measure_laplacian_gradient_norm_of_harmonic
    [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    {U : Set M} (hU : IsOpen U) (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : ricciBoundedBelowOn g U (-κ))
    (η : C^∞⟮I, M; ℝ⟯) (hηc : HasCompactSupport (η : M → ℝ))
    (hηU : tsupport (η : M → ℝ) ⊆ U) (hη0 : ∀ x, 0 ≤ η x) :
    ∃ ν : Measure M, ν.Regular ∧ IsFiniteMeasureOnCompacts ν ∧
      ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
        (∫ x, Real.sqrt (normGradSqFun g u x) * ΔG g (η * φ) x
          ∂riemannianVolumeMeasure I M g) = (∫ x, φ x ∂ν) -
          κ * ∫ x, Real.sqrt (normGradSqFun g u x) * (η * φ) x
            ∂riemannianVolumeMeasure I M g := by
  obtain ⟨F, hF, hFu⟩ := exists_contMDiff_eq_near_closed_of_contMDiffOn
    (isClosed_tsupport η) hU hηU hu
  let V := U ∩ interior {x | F x = u x}
  have hV : IsOpen V := hU.inter isOpen_interior
  have hηV : tsupport (η : M → ℝ) ⊆ V := fun x hx =>
    ⟨hηU hx, mem_interior_iff_mem_nhds.mpr (hFu x hx)⟩
  have hFV : ∀ x ∈ V, laplacian (LeviCivita g) g F x = 0 := by
    intro x hx
    have heq : F =ᶠ[𝓝 x] u := mem_interior_iff_mem_nhds.mp hx.2
    rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g hF.contMDiffAt
      (hu.contMDiffAt (hU.mem_nhds hx.1)) heq]
    exact hharm x hx.1
  have hq := (normGradSqFun_contMDiff g hF).continuous.sqrt
  have hw := neg_gradient_norm_isLaplacianLEDistributionalOn_of_harmonic
    g hF hV hFV hκ (fun x hx v => hRic x hx.1 v)
  obtain ⟨ν, hνr, hνf, hν⟩ := exists_regular_measure_of_local_laplacian_lower_bound
    g hq (continuous_const.mul hq) hw η hηc hηV hη0
  refine ⟨ν, hνr, hνf, ?_⟩
  intro φ hφ
  have hEq (x : M) (hx : x ∈ tsupport (η : M → ℝ)) :
      normGradSqFun g F x = normGradSqFun g u x := by
    simp only [normGradSqFun_def, gradFun_def]
    rw [(hFu x hx).mfderiv_eq]
    rfl
  have hleft : (fun x => Real.sqrt (normGradSqFun g F x) * ΔG g (η * φ) x) =
      (fun x => Real.sqrt (normGradSqFun g u x) * ΔG g (η * φ) x) := by
    funext x
    by_cases hx : x ∈ tsupport (η : M → ℝ)
    · rw [hEq x hx]
    · have heq : (fun y => (η * φ) y) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
        change η y * φ y = 0
        simp only [hy, Pi.zero_apply, zero_mul]
      have hz : ΔG g (η * φ) x = 0 := by
        change ΔG g ⟨(η * φ : C^∞⟮I, M; ℝ⟯), (η * φ).contMDiff⟩ x = 0
        rw [← laplacian_levi_eq g (η * φ).contMDiff x,
          laplacian_congr_of_eventuallyEq (LeviCivita g) g (η * φ).contMDiff.contMDiffAt
            contMDiffAt_const heq, laplacian_const]
      simp only [hz, mul_zero]
  have hright : (fun x => (κ * Real.sqrt (normGradSqFun g F x)) * (η * φ) x) =
      (fun x => (κ * Real.sqrt (normGradSqFun g u x)) * (η * φ) x) := by
    funext x
    by_cases hx : x ∈ tsupport (η : M → ℝ)
    · rw [hEq x hx]
    · have hz : (η * φ) x = 0 := by
        change η x * φ x = 0
        rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
      simp only [hz, mul_zero]
  have hh := hν φ hφ
  change (∫ x, Real.sqrt (normGradSqFun g F x) * ΔG g (η * φ) x
    ∂riemannianVolumeMeasure I M g) + (∫ x, (κ * Real.sqrt (normGradSqFun g F x)) * (η * φ) x
    ∂riemannianVolumeMeasure I M g) = ∫ x, φ x ∂ν at hh
  rw [hleft, hright] at hh
  simp only [mul_assoc, integral_const_mul] at hh
  linarith

end DifferentialGeometry
