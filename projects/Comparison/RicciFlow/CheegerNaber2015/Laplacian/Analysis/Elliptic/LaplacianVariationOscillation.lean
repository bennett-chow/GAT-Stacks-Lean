/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocalizedLaplacianVariation
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.CutoffOscillation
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
theorem exists_signed_measure_laplacian_variation_le_oscillation
    (g : SmoothRiemannianMetric I M) {u b : M → ℝ}
    (hu : Continuous u) (hb : Continuous b) (hb0 : ∀ x, 0 ≤ b x) {U : Set M}
    (hweak : IsLaplacianLEDistributionalOn g (fun x => -u x) b U)
    (η : C^∞⟮I, M; ℝ⟯) {K : Set M} (hK : IsCompact K)
    (hηK : tsupport (η : M → ℝ) ⊆ K)
    (hηU : tsupport (η : M → ℝ) ⊆ U) (hη0 : ∀ x, 0 ≤ η x)
    (hη1 : ∀ x, η x ≤ 1) {D : ℝ} (hΔ : ∀ x ∈ K, |ΔG g η x| ≤ D) (c : ℝ) :
    ∃ σ : SignedMeasure M, IsFiniteMeasure σ.variation ∧
      σ.variation (tsupport (η : M → ℝ))ᶜ = 0 ∧
      σ.toJordanDecomposition.negPart ≤ (riemannianVolumeMeasure I M g).withDensity
        (fun x => ENNReal.ofReal (b x * η x)) ∧
      (∀ A : Set M, 0 ≤ σ.singularPart (riemannianVolumeMeasure I M g) A) ∧
      σ.variation univ ≤ ENNReal.ofReal
        (D * (∫ x in K, |u x - c| ∂riemannianVolumeMeasure I M g) +
          2 * ∫ x in K, b x ∂riemannianVolumeMeasure I M g) ∧
      ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
        (∫ᵛ x, φ x ∂<•σ) =
          ∫ x, u x * ΔG g (η * φ) x ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hηc : HasCompactSupport (η : M → ℝ) :=
    hK.of_isClosed_subset (isClosed_tsupport _) hηK
  obtain ⟨σ, hσf, hσs, hσneg, hσsing, hσm, hσ⟩ :=
    exists_signed_measure_laplacian_variation_le_cutoff_integrals
      g hu hb hb0 hweak η hηc hηU hη0
  have hosc := integral_mul_laplacian_le_oscillation_cutoff g hu η hK hηK hΔ c
  have hbnd : (∫ x, b x * η x ∂μ) ≤ ∫ x in K, b x ∂μ := by
    have heq : (∫ x, b x * η x ∂μ) = ∫ x in K, b x * η x ∂μ := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hηK h)), mul_zero]
    rw [heq]
    apply setIntegral_mono_on
      ((hb.mul η.contMDiff.continuous).continuousOn.integrableOn_compact hK)
      (hb.continuousOn.integrableOn_compact hK) hK.measurableSet
    intro x _
    exact mul_le_of_le_one_right (hb0 x) (hη1 x)
  refine ⟨σ, hσf, hσs, hσneg, hσsing, hσm.trans (ENNReal.ofReal_le_ofReal ?_), hσ⟩
  exact add_le_add hosc (mul_le_mul_of_nonneg_left hbnd (by norm_num))
end DifferentialGeometry
