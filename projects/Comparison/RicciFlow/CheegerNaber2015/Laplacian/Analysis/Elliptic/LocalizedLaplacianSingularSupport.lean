/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocalizedLaplacianTotalMass
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocalLaplacianSingularSupport
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.MeasureTheory.SignedCorrectionSingular
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.MeasureTheory.SignedSingularPart
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub
import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-! Actual local Laplacians with singular variation confined to the original zero-set boundary. -/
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

/-- A continuous weak Laplacian has a native signed cutoff measure. On an open
set where the cutoff equals one and the represented function is smooth off its
zero set, its singular variation is supported on that zero-set boundary. -/
theorem exists_signed_measure_laplacian_variation_with_singular_support
    (g : SmoothRiemannianMetric I M) {u b : M → ℝ}
    (hu : Continuous u) (hb : Continuous b) (hb0 : ∀ x, 0 ≤ b x) {U : Set M}
    (hweak : IsLaplacianLEDistributionalOn g (fun x => -u x) b U)
    (η : C^∞⟮I, M; ℝ⟯) (hηc : HasCompactSupport (η : M → ℝ))
    (hηU : tsupport (η : M → ℝ) ⊆ U) (hη0 : ∀ x, 0 ≤ η x)
    {A : Set M} (hA : IsOpen A) (hηone : EqOn (η : M → ℝ) (fun _ => 1) A)
    {v : M → ℝ} (huv : EqOn u v A)
    (hv : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ v (A ∩ {x | v x = 0}ᶜ)) :
    ∃ σ : SignedMeasure M, IsFiniteMeasure σ.variation ∧
      σ.variation (tsupport (η : M → ℝ))ᶜ = 0 ∧
      σ.toJordanDecomposition.negPart ≤ (riemannianVolumeMeasure I M g).withDensity
        (fun x => ENNReal.ofReal (b x * η x)) ∧
      (∀ A : Set M, 0 ≤ σ.singularPart (riemannianVolumeMeasure I M g) A) ∧
      (σ.singularPart (riemannianVolumeMeasure I M g)).variation
        (A ∩ (frontier {x | v x = 0})ᶜ) = 0 ∧
      σ.variation univ ≤ ENNReal.ofReal
        ((∫ x, u x * ΔG g η x ∂riemannianVolumeMeasure I M g) +
          2 * ∫ x, b x * η x ∂riemannianVolumeMeasure I M g) ∧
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
  have hνA (φ : C^∞⟮I, M; ℝ⟯) (hφ : HasCompactSupport (φ : M → ℝ))
      (hs : tsupport (φ : M → ℝ) ⊆ A) :
      (∫ x, v x * ΔG g φ x ∂μ) + (∫ x, b x * φ x ∂μ) = ∫ x, φ x ∂ν := by
    have hprod : η * φ = φ := by
      ext x
      change η x * φ x = φ x
      by_cases hx : x ∈ A
      · rw [hηone hx, one_mul]
      · have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
        simp only [hz, mul_zero]
    have hq : (fun x => u x * ΔG g φ x) = (fun x => v x * ΔG g φ x) := by
      funext x
      by_cases hx : x ∈ A
      · rw [huv hx]
      · have hz : ΔG g φ x = 0 := by
          change ΔG g ⟨φ, φ.contMDiff⟩ x = 0
          rw [Δ_g_congr_of_eventuallyEq g φ.contMDiff contMDiff_const
            (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hs h)))]
          exact Δ_g_const g 0 x
        simp only [hz, mul_zero]
    simpa only [hprod, hq] using hν φ hφ
  have hνsing := singularPart_inter_compl_frontier_zero_eq_zero_of_local_laplacian
    g hb hA hv hνA
  have hσsupp : (σ.singularPart μ).variation (A ∩ (frontier {x | v x = 0})ᶜ) = 0 := by
    rw [show σ = ν.toSignedMeasure - ρ.toSignedMeasure from rfl,
      Measure.variation_singularPart_sub_toSignedMeasure_eq ν ρ μ
        (withDensity_absolutelyContinuous μ _)]
    exact hνsing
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
  have hneg : σ.toJordanDecomposition.negPart ≤ ρ := by
    simp only [σ, Measure.toJordanDecomposition_toSignedMeasure_sub,
      Measure.jordanDecompositionOfToSignedMeasureSub_negPart]
    exact Measure.sub_le
  have hsing (A : Set M) : 0 ≤ σ.singularPart μ A :=
    σ.singularPart_nonneg_of_negPart_absolutelyContinuous μ
      ((Measure.absolutelyContinuous_of_le hneg).trans (withDensity_absolutelyContinuous μ _)) A
  have hνmass := measure_univ_toReal_of_local_laplacian_identity g η hηc hν
  have hm : Measurable (fun x => ENNReal.ofReal (d x)) :=
    ENNReal.measurable_ofReal.comp hd.measurable
  have hρmass : (ρ univ).toReal = ∫ x, b x * η x ∂μ := by
    calc
      _ = ∫ _ : M, (1 : ℝ) ∂ρ := by simp [Measure.real]
      _ = ∫ x, b x * η x ∂μ := by
        rw [show ρ = μ.withDensity (fun x => ENNReal.ofReal (d x)) from rfl,
          integral_withDensity_eq_integral_toReal_smul hm
            (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        simp only [ENNReal.toReal_ofReal (hd0 _), smul_eq_mul, mul_one, d]
  have hmass : σ.variation univ ≤ ENNReal.ofReal
      ((∫ x, u x * ΔG g η x ∂μ) + 2 * ∫ x, b x * η x ∂μ) := by
    calc
      _ ≤ ν univ + ρ univ := by
        simpa only [Measure.add_apply] using Measure.le_iff'.mp hvar univ
      _ = ENNReal.ofReal ((ν univ).toReal + (ρ univ).toReal) := by
        rw [ENNReal.ofReal_add (ENNReal.toReal_nonneg) (ENNReal.toReal_nonneg),
          ENNReal.ofReal_toReal (measure_ne_top ν univ),
          ENNReal.ofReal_toReal (measure_ne_top ρ univ)]
      _ = _ := by rw [hνmass, hρmass]; congr 1; ring
  refine ⟨σ, inferInstance, ?_, hneg, hsing, hσsupp, hmass, ?_⟩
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

end DifferentialGeometry
