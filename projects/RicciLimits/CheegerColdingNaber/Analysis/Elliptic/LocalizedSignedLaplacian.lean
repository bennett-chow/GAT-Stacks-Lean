/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.LocalizedLaplacianMeasure
import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-! Actual finite signed measures for localized distributional Laplacians. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A continuous scalar function with a nonnegative continuous lower-bound error
has an actual finite signed Laplacian after multiplication by a compact smooth
cutoff. Its native total variation is supported on that same cutoff. -/
theorem exists_signed_measure_of_local_laplacian_lower_bound
    (g : SmoothRiemannianMetric I M) {u b : M → ℝ}
    (hu : Continuous u) (hb : Continuous b) (hb0 : ∀ x, 0 ≤ b x) {U : Set M}
    (hweak : IsLaplacianLEDistributionalOn g (fun x => -u x) b U)
    (η : C^∞⟮I, M; ℝ⟯) (hηc : HasCompactSupport (η : M → ℝ))
    (hηU : tsupport (η : M → ℝ) ⊆ U) (hη0 : ∀ x, 0 ≤ η x) :
    ∃ σ : SignedMeasure M, IsFiniteMeasure σ.variation ∧
      σ.variation (tsupport (η : M → ℝ))ᶜ = 0 ∧
      ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
        (∫ᵛ x, φ x ∂<•σ) =
          ∫ x, u x * ΔG g (η * φ) x ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  obtain ⟨ν, hνr, _, hν⟩ := exists_regular_measure_of_local_laplacian_lower_bound
    g hu hb hweak η hηc hηU hη0
  let : ν.Regular := hνr
  have hνzero := measure_compl_tsupport_eq_zero_of_local_laplacian_identity g η hν
  let : IsFiniteMeasure ν := ⟨by
    rw [← measure_of_measure_compl_eq_zero hνzero]
    exact hηc.measure_lt_top⟩
  let d := fun x => b x * η x
  have hd : Continuous d := hb.mul η.contMDiff.continuous
  have hdint : Integrable d μ := hd.integrable_of_hasCompactSupport hηc.mul_left
  have hd0 (x : M) : 0 ≤ d x := mul_nonneg (hb0 x) (hη0 x)
  let ρ := μ.withDensity (fun x => ENNReal.ofReal (d x))
  let : IsFiniteMeasure ρ := isFiniteMeasure_withDensity_ofReal hdint.2
  let σ := ν.toSignedMeasure - ρ.toSignedMeasure
  have hvar : σ.variation ≤ ν + ρ := by
    simpa only [σ, Measure.variation_toSignedMeasure] using
      (VectorMeasure.variation_sub_le (μ := ν.toSignedMeasure) (ν := ρ.toSignedMeasure))
  let : IsFiniteMeasure σ.variation := isFiniteMeasure_of_le (ν + ρ) hvar
  have hρzero : ρ (tsupport (η : M → ℝ))ᶜ = 0 := by
    rw [show ρ = μ.withDensity (fun x => ENNReal.ofReal (d x)) from rfl,
      withDensity_apply _ (isClosed_tsupport _).measurableSet.compl]
    rw [← lintegral_zero (μ := μ.restrict (tsupport (η : M → ℝ))ᶜ)]
    apply lintegral_congr_ae
    apply ae_restrict_of_forall_mem (isClosed_tsupport _).measurableSet.compl
    intro x hx
    simp only [d, image_eq_zero_of_notMem_tsupport hx, mul_zero, ENNReal.ofReal_zero]
  refine ⟨σ, inferInstance, ?_, ?_⟩
  · have hh := Measure.le_iff'.mp hvar (tsupport (η : M → ℝ))ᶜ
    have hle : σ.variation (tsupport (η : M → ℝ))ᶜ ≤ 0 := by
      simpa only [Measure.add_apply, hνzero, hρzero, add_zero] using hh
    exact le_antisymm hle bot_le
  · intro φ hφ
    have hφν : ν.toSignedMeasure.Integrable (φ : M → ℝ) := by
      simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using
        φ.contMDiff.continuous.integrable_of_hasCompactSupport hφ (μ := ν)
    have hφρ : ρ.toSignedMeasure.Integrable (φ : M → ℝ) := by
      simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using
        φ.contMDiff.continuous.integrable_of_hasCompactSupport hφ (μ := ρ)
    change (∫ᵛ x, φ x ∂<•(ν.toSignedMeasure - ρ.toSignedMeasure)) = _
    rw [VectorMeasure.integral_sub_vectorMeasure hφν hφρ,
      VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]
    have hm : Measurable (fun x => ENNReal.ofReal (d x)) :=
      ENNReal.measurable_ofReal.comp hd.measurable
    have hρ : (∫ x, φ x ∂ρ) = ∫ x, b x * (η * φ) x ∂μ := by
      rw [show ρ = μ.withDensity (fun x => ENNReal.ofReal (d x)) from rfl,
        integral_withDensity_eq_integral_toReal_smul hm
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change (ENNReal.ofReal (d x)).toReal • φ x = b x * (η * φ) x
        rw [ENNReal.toReal_ofReal (hd0 x), smul_eq_mul]
        change (b x * η x) * φ x = b x * (η x * φ x)
        ring
    rw [hρ]
    have hh := hν φ hφ
    linarith

/-- For a function smooth and harmonic only on the given open domain, the actual
localized gradient-length Laplacian is a finite signed measure, including its
critical points and retaining the original product tests. -/
theorem exists_local_signed_measure_laplacian_gradient_norm_of_harmonic
    [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    {U : Set M} (hU : IsOpen U) (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : ricciBoundedBelowOn g U (-κ))
    (η : C^∞⟮I, M; ℝ⟯) (hηc : HasCompactSupport (η : M → ℝ))
    (hηU : tsupport (η : M → ℝ) ⊆ U) (hη0 : ∀ x, 0 ≤ η x) :
    ∃ σ : SignedMeasure M, IsFiniteMeasure σ.variation ∧
      σ.variation (tsupport (η : M → ℝ))ᶜ = 0 ∧
      ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
        (∫ᵛ x, φ x ∂<•σ) = ∫ x, Real.sqrt (normGradSqFun g u x) * ΔG g (η * φ) x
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
  obtain ⟨σ, hσf, hσs, hσ⟩ := exists_signed_measure_of_local_laplacian_lower_bound
    g hq (continuous_const.mul hq) (fun x => mul_nonneg hκ (Real.sqrt_nonneg _))
    (neg_gradient_norm_isLaplacianLEDistributionalOn_of_harmonic g hF hV hFV hκ
      (fun x hx v => hRic x hx.1 v)) η hηc hηV hη0
  refine ⟨σ, hσf, hσs, ?_⟩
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
  have hh := hσ φ hφ
  rw [hleft] at hh
  exact hh

end DifferentialGeometry
