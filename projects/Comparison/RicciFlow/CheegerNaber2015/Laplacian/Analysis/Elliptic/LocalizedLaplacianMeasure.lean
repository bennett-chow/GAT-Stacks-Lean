/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.LocalMeasureExt
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.GradientNormMeasure

/-! The actual localized Laplacian measure is supported on the cutoff support. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian.VolumeComparison
  Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An actual measure representing a localized Laplacian has zero mass outside
the topological support of the original cutoff. No support premise is assumed. -/
theorem measure_compl_tsupport_eq_zero_of_local_laplacian_identity
    (g : SmoothRiemannianMetric I M) (η : C^∞⟮I, M; ℝ⟯)
    {u b : M → ℝ} {ν : Measure M} [ν.Regular]
    (hν : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      (∫ x, u x * ΔG g (η * φ) x ∂riemannianVolumeMeasure I M g) +
        (∫ x, b x * (η * φ) x ∂riemannianVolumeMeasure I M g) = ∫ x, φ x ∂ν) :
    ν (tsupport (η : M → ℝ))ᶜ = 0 := by
  have heq : ν.restrict (tsupport (η : M → ℝ))ᶜ = (0 : Measure M).restrict
      (tsupport (η : M → ℝ))ᶜ := by
    apply restrict_eq_of_integral_eq_smooth_supported (I := I) (isClosed_tsupport _).isOpen_compl
    intro φ hφ hs
    have hz : η * φ = (0 : C^∞⟮I, M; ℝ⟯) := by
      ext x
      change η x * φ x = 0
      by_cases hx : x ∈ tsupport (η : M → ℝ)
      · have hn : x ∉ tsupport (φ : M → ℝ) := fun h => hs h hx
        rw [image_eq_zero_of_notMem_tsupport hn, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    have hh := hν φ hφ
    rw [hz] at hh
    have hlap (x : M) : ΔG g (0 : C^∞⟮I, M; ℝ⟯) x = 0 := Δ_g_const g 0 x
    simp only [hlap, ContMDiffMap.coe_zero, Pi.zero_apply, mul_zero, integral_zero,
      add_zero] at hh
    rw [integral_zero_measure]
    exact hh.symm
  have hm := congrArg (fun σ : Measure M => σ univ) heq
  simpa using hm

/-- Local harmonic-gradient length has a finite actual correction measure on
every compact smooth cutoff, supported on that same cutoff support. -/
theorem exists_finite_local_measure_laplacian_gradient_norm_of_harmonic
    [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    {U : Set M} (hU : IsOpen U) (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : ricciBoundedBelowOn g U (-κ))
    (η : C^∞⟮I, M; ℝ⟯) (hηc : HasCompactSupport (η : M → ℝ))
    (hηU : tsupport (η : M → ℝ) ⊆ U) (hη0 : ∀ x, 0 ≤ η x) :
    ∃ ν : Measure M, ν.Regular ∧ IsFiniteMeasure ν ∧
      ν (tsupport (η : M → ℝ))ᶜ = 0 ∧
      ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
        (∫ x, Real.sqrt (normGradSqFun g u x) * ΔG g (η * φ) x
          ∂riemannianVolumeMeasure I M g) = (∫ x, φ x ∂ν) -
          κ * ∫ x, Real.sqrt (normGradSqFun g u x) * (η * φ) x
            ∂riemannianVolumeMeasure I M g := by
  obtain ⟨ν, hνr, _, hν⟩ := exists_local_regular_measure_laplacian_gradient_norm_of_harmonic
    g hU hu hharm hκ hRic η hηc hηU hη0
  let : ν.Regular := hνr
  have hid : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      (∫ x, Real.sqrt (normGradSqFun g u x) * ΔG g (η * φ) x
        ∂riemannianVolumeMeasure I M g) +
        (∫ x, (κ * Real.sqrt (normGradSqFun g u x)) * (η * φ) x
          ∂riemannianVolumeMeasure I M g) = ∫ x, φ x ∂ν := by
    intro φ hφ
    have hh := hν φ hφ
    simp only [mul_assoc, integral_const_mul]
    linarith
  have hzero := measure_compl_tsupport_eq_zero_of_local_laplacian_identity g η hid
  have hf : IsFiniteMeasure ν := by
    constructor
    rw [← measure_of_measure_compl_eq_zero hzero]
    exact hηc.measure_lt_top
  exact ⟨ν, hνr, hf, hzero, hν⟩

end DifferentialGeometry
