/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Integration.BoundedCutoffBochner
import RicciFlow.Geometry.Operator.JetYoung
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Manifold.SmoothLocalExtension

/-! Interior full-energy estimates for functions smooth only on the working domain. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Integration
open DifferentialGeometry Geometry.Operator Geometry.Connection Integral.Measure
open Geometry.Riemannian.BonnetMyers RicciFlow.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Local smoothness on an open neighborhood of the cutoff support suffices.
All forcing and gradient integrals concern the original function on that support. -/
theorem integral_correctedJetEnergy_le_cutoff_bounds_of_contMDiffOn
    (g : SmoothRiemannianMetric I M) {w ψ : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hw : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ w U)
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hc : HasCompactSupport ψ)
    (hsU : tsupport ψ ⊆ U) (hψ0 : ∀ x, 0 ≤ ψ x) (hψ1 : ∀ x, ψ x ≤ 1)
    {D B κ : ℝ} (hD : 0 ≤ D) (hκ : 0 ≤ κ)
    (hΔ : ∀ x ∈ tsupport ψ, laplacian (LeviCivita g) g ψ x ≤ D)
    (hB : ∀ x ∈ tsupport ψ, normGradSqFun g ψ x ≤ B) :
    (∫ x, ψ x ^ 2 * correctedJetEnergy g κ x (hessTensorAt g w x) (gradFun g w x)
      ∂riemannianVolumeMeasure I M g) ≤
      2 * (∫ x in tsupport ψ, (laplacian (LeviCivita g) g w x) ^ 2
        ∂riemannianVolumeMeasure I M g) +
      (D + 2 * B + 2 * κ) * (∫ x in tsupport ψ, normGradSqFun g w x
        ∂riemannianVolumeMeasure I M g) := by
  obtain ⟨F, hF, hFw⟩ := exists_contMDiff_eq_near_closed_of_contMDiffOn
    (isClosed_tsupport ψ) hU hsU hw
  have hg (x : M) (hx : x ∈ tsupport ψ) : gradFun g F x = gradFun g w x := by
    simp only [gradFun_def]
    rw [(hFw x hx).mfderiv_eq]
    rfl
  have hL (x : M) (hx : x ∈ tsupport ψ) :
      laplacian (LeviCivita g) g F x = laplacian (LeviCivita g) g w x :=
    laplacian_congr_of_eventuallyEq (LeviCivita g) g hF.contMDiffAt
      (hw.contMDiffAt (hU.mem_nhds (hsU hx))) (hFw x hx)
  have hJ : (fun x => ψ x ^ 2 * correctedJetEnergy g κ x
      (hessTensorAt g F x) (gradFun g F x)) = fun x => ψ x ^ 2 *
        correctedJetEnergy g κ x (hessTensorAt g w x) (gradFun g w x) := by
    funext x
    by_cases hx : x ∈ tsupport ψ
    · rw [hessTensorAt_congr_of_eventuallyEq g (hFw x hx), hg x hx]
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp
  have hforce : (∫ x in tsupport ψ, (laplacian (LeviCivita g) g F x) ^ 2
      ∂riemannianVolumeMeasure I M g) = ∫ x in tsupport ψ,
        (laplacian (LeviCivita g) g w x) ^ 2 ∂riemannianVolumeMeasure I M g := by
    apply setIntegral_congr_fun hc.measurableSet
    intro x hx
    change (laplacian (LeviCivita g) g F x) ^ 2 =
      (laplacian (LeviCivita g) g w x) ^ 2
    rw [hL x hx]
  have hgrad : (∫ x in tsupport ψ, normGradSqFun g F x ∂riemannianVolumeMeasure I M g) =
      ∫ x in tsupport ψ, normGradSqFun g w x ∂riemannianVolumeMeasure I M g := by
    apply setIntegral_congr_fun hc.measurableSet
    intro x hx
    simp only [normGradSqFun, hg x hx]
  have hb := integral_correctedJetEnergy_le_cutoff_bounds g hF hψ hc hψ0 hψ1 hD hκ hΔ hB
  rwa [hJ, hforce, hgrad] at hb

/-- Under the Ricci lower bound, a cutoff equal to one on the inner region gives
an estimate for its entire corrected Hessian-Ricci-gradient energy. -/
theorem setIntegral_correctedJetEnergy_le_cutoff_bounds
    (g : SmoothRiemannianMetric I M) {w ψ : M → ℝ} {U A : Set M}
    (hU : IsOpen U) (hA : MeasurableSet A) (hw : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ w U)
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hc : HasCompactSupport ψ)
    (hsU : tsupport ψ ⊆ U) (hψ0 : ∀ x, 0 ≤ ψ x) (hψ1 : ∀ x, ψ x ≤ 1)
    (hψA : EqOn ψ (fun _ => 1) A)
    {D B κ : ℝ} (hD : 0 ≤ D) (hκ : 0 ≤ κ) (hRic : RicciBoundedBelow g (-κ))
    (hΔ : ∀ x ∈ tsupport ψ, laplacian (LeviCivita g) g ψ x ≤ D)
    (hB : ∀ x ∈ tsupport ψ, normGradSqFun g ψ x ≤ B) :
    (∫ x in A, correctedJetEnergy g κ x (hessTensorAt g w x) (gradFun g w x)
      ∂riemannianVolumeMeasure I M g) ≤
      2 * (∫ x in tsupport ψ, (laplacian (LeviCivita g) g w x) ^ 2
        ∂riemannianVolumeMeasure I M g) +
      (D + 2 * B + 2 * κ) * (∫ x in tsupport ψ, normGradSqFun g w x
        ∂riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  obtain ⟨F, hF, hFw⟩ := exists_contMDiff_eq_near_closed_of_contMDiffOn
    (isClosed_tsupport ψ) hU hsU hw
  have hJ : Continuous (fun x => correctedJetEnergy g κ x
      (hessTensorAt g F x) (gradFun g F x)) := by
    simpa only [zero_smul, sub_zero] using continuous_correctedHessianEnergy g 0 κ hF
  have hs₂ : Function.support (fun x => ψ x ^ 2) ⊆ tsupport ψ := by
    intro x hx
    apply subset_tsupport ψ
    intro hz
    apply hx
    change ψ x ^ 2 = 0
    rw [hz]
    norm_num
  have hc₂ := HasCompactSupport.of_support_subset_isCompact hc hs₂
  have hJi : Integrable (fun x => ψ x ^ 2 * correctedJetEnergy g κ x
      (hessTensorAt g w x) (gradFun g w x)) μ := by
    apply (((hψ.continuous.pow 2).mul hJ).integrable_of_hasCompactSupport hc₂.mul_right).congr
    filter_upwards [] with x
    change ψ x ^ 2 * correctedJetEnergy g κ x (hessTensorAt g F x) (gradFun g F x) =
      ψ x ^ 2 * correctedJetEnergy g κ x (hessTensorAt g w x) (gradFun g w x)
    by_cases hx : x ∈ tsupport ψ
    · have hg : gradFun g F x = gradFun g w x := by
        simp only [gradFun_def]
        rw [(hFw x hx).mfderiv_eq]
        rfl
      rw [hessTensorAt_congr_of_eventuallyEq g (hFw x hx), hg]
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp
  have heq : (∫ x in A, correctedJetEnergy g κ x (hessTensorAt g w x) (gradFun g w x) ∂μ) =
      ∫ x in A, ψ x ^ 2 * correctedJetEnergy g κ x
        (hessTensorAt g w x) (gradFun g w x) ∂μ := by
    apply setIntegral_congr_fun hA
    intro x hx
    change correctedJetEnergy g κ x (hessTensorAt g w x) (gradFun g w x) =
      ψ x ^ 2 * correctedJetEnergy g κ x (hessTensorAt g w x) (gradFun g w x)
    rw [hψA hx, one_pow, one_mul]
  rw [heq]
  exact (setIntegral_le_integral hJi (Eventually.of_forall (fun x =>
    mul_nonneg (sq_nonneg _) (correctedJetEnergy_nonneg g hκ hRic x _ _)))).trans
      (integral_correctedJetEnergy_le_cutoff_bounds_of_contMDiffOn
        g hU hw hψ hc hsU hψ0 hψ1 hD hκ hΔ hB)

/-- If the forcing and gradient energies are integrable on the working domain,
the compact buffer integrals may be enlarged to that domain. -/
theorem setIntegral_correctedJetEnergy_le_domain_bounds
    (g : SmoothRiemannianMetric I M) {w ψ : M → ℝ} {U A : Set M}
    (hU : IsOpen U) (hA : MeasurableSet A) (hw : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ w U)
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hc : HasCompactSupport ψ)
    (hsU : tsupport ψ ⊆ U) (hψ0 : ∀ x, 0 ≤ ψ x) (hψ1 : ∀ x, ψ x ≤ 1)
    (hψA : EqOn ψ (fun _ => 1) A)
    {D B κ : ℝ} (hD : 0 ≤ D) (hB0 : 0 ≤ B) (hκ : 0 ≤ κ)
    (hRic : RicciBoundedBelow g (-κ))
    (hΔ : ∀ x ∈ tsupport ψ, laplacian (LeviCivita g) g ψ x ≤ D)
    (hB : ∀ x ∈ tsupport ψ, normGradSqFun g ψ x ≤ B)
    (hFi : IntegrableOn (fun x => (laplacian (LeviCivita g) g w x) ^ 2) U
      (riemannianVolumeMeasure I M g))
    (hGi : IntegrableOn (normGradSqFun g w) U (riemannianVolumeMeasure I M g)) :
    (∫ x in A, correctedJetEnergy g κ x (hessTensorAt g w x) (gradFun g w x)
      ∂riemannianVolumeMeasure I M g) ≤
      2 * (∫ x in U, (laplacian (LeviCivita g) g w x) ^ 2
        ∂riemannianVolumeMeasure I M g) +
      (D + 2 * B + 2 * κ) * (∫ x in U, normGradSqFun g w x
        ∂riemannianVolumeMeasure I M g) := by
  have hF := setIntegral_mono_set hFi (Eventually.of_forall (fun x => sq_nonneg _))
    (Eventually.of_forall hsU)
  have hG := setIntegral_mono_set hGi
    (Eventually.of_forall (normGradSqFun_nonneg g w)) (Eventually.of_forall hsU)
  have hb := setIntegral_correctedJetEnergy_le_cutoff_bounds
    g hU hA hw hψ hc hsU hψ0 hψ1 hψA hD hκ hRic hΔ hB
  exact hb.trans (add_le_add (mul_le_mul_of_nonneg_left hF (by norm_num))
    (mul_le_mul_of_nonneg_left hG (by positivity)))

end RicciFlow.Analysis.Integration
