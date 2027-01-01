/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Integration.SquaredCutoffBochner
import RicciFlow.MeasureTheory.SupportedWeight

/-! Full corrected energy controlled by the Laplacian and gradient on a cutoff buffer. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Integration
open DifferentialGeometry Geometry.Operator Geometry.Connection Integral.Measure
open RicciFlow.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The complete corrected energy is bounded using only an upper Laplacian bound
and a squared-gradient bound for a compact cutoff. -/
theorem integral_correctedJetEnergy_le_cutoff_bounds
    (g : SmoothRiemannianMetric I M) {w ψ : M → ℝ}
    (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ)
    (hc : HasCompactSupport ψ) (hψ0 : ∀ x, 0 ≤ ψ x) (hψ1 : ∀ x, ψ x ≤ 1)
    {D B κ : ℝ} (hD : 0 ≤ D) (hκ : 0 ≤ κ)
    (hΔ : ∀ x ∈ tsupport ψ, laplacian (LeviCivita g) g ψ x ≤ D)
    (hB : ∀ x ∈ tsupport ψ, normGradSqFun g ψ x ≤ B) :
    (∫ x, ψ x ^ 2 * correctedJetEnergy g κ x (hessTensorAt g w x) (gradFun g w x)
      ∂riemannianVolumeMeasure I M g) ≤
      2 * (∫ x in tsupport ψ, (laplacian (LeviCivita g) g w x) ^ 2
        ∂riemannianVolumeMeasure I M g) +
      (D + 2 * B + 2 * κ) * (∫ x in tsupport ψ, normGradSqFun g w x
        ∂riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hL := contMDiff_laplacian_leviCivita g hw
  have hG := normGradSqFun_contMDiff g hw
  have hGψ := normGradSqFun_contMDiff g hψ
  have hLψ := contMDiff_laplacian_leviCivita g hψ
  have hs₂ : Function.support (fun x => ψ x ^ 2) ⊆ tsupport ψ := by
    intro x hx
    apply subset_tsupport ψ
    intro hz
    apply hx
    change ψ x ^ 2 = 0
    rw [hz]
    norm_num
  have hc₂ : HasCompactSupport (fun x => ψ x ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact hc hs₂
  have hsq : ∀ x ∈ tsupport ψ, ψ x ^ 2 ≤ (1 : ℝ) := by
    intro x _
    nlinarith only [hψ0 x, hψ1 x]
  have hF : IntegrableOn (fun x => (laplacian (LeviCivita g) g w x) ^ 2) (tsupport ψ) μ :=
    (hL.continuous.pow 2).continuousOn.integrableOn_compact hc
  have hGi : IntegrableOn (normGradSqFun g w) (tsupport ψ) μ :=
    hG.continuous.continuousOn.integrableOn_compact hc
  have hG0 : ∀ x ∈ tsupport ψ, 0 ≤ normGradSqFun g w x := by
    intro x _
    exact metric_inner_self_nonneg g x _
  have h₁ := integral_mul_le_of_support_bound hc.measurableSet hs₂
    (((hψ.continuous.pow 2).mul (hL.continuous.pow 2)).integrable_of_hasCompactSupport
      hc₂.mul_right (μ := μ)) hF (fun x _ => sq_nonneg _) hsq
  have hsA : Function.support (fun x => ψ x * laplacian (LeviCivita g) g ψ x) ⊆
      tsupport ψ := by
    intro x hx
    apply subset_tsupport ψ
    intro hz
    exact hx (by change ψ x * _ = 0; rw [hz, zero_mul])
  have h₂ := integral_mul_le_of_support_bound hc.measurableSet hsA
    (((hψ.continuous.mul hLψ.continuous).mul hG.continuous).integrable_of_hasCompactSupport
      hc.mul_right.mul_right (μ := μ)) hGi hG0 (C := D) (by
        intro x hx
        calc
          ψ x * laplacian (LeviCivita g) g ψ x ≤ ψ x * D :=
            mul_le_mul_of_nonneg_left (hΔ x hx) (hψ0 x)
          _ ≤ D := by nlinarith only [hψ1 x, hD])
  have hsG : Function.support (normGradSqFun g ψ) ⊆ tsupport ψ :=
    (subset_tsupport _).trans (tsupport_normGradSqFun_subset g ψ)
  have h₃ := integral_mul_le_of_support_bound hc.measurableSet hsG
    ((hGψ.continuous.mul hG.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_normGradSqFun g hc).mul_right (μ := μ)) hGi hG0 hB
  have h₄ := integral_mul_le_of_support_bound hc.measurableSet hs₂
    (((hψ.continuous.pow 2).mul hG.continuous).integrable_of_hasCompactSupport
      hc₂.mul_right (μ := μ)) hGi hG0 hsq
  simp only [one_mul] at h₁ h₄
  have h₄' := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 2 * κ by positivity)
  have hb := integral_squaredCutoff_correctedJetEnergy_le g hw hψ hc κ
  dsimp only [μ] at h₁ h₂ h₃ h₄'
  simp only [Pi.pow_apply] at h₁
  nlinarith only [hb, h₁, h₂, h₃, h₄']

end RicciFlow.Analysis.Integration
