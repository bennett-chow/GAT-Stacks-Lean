/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.MixedHarmonicIntegralBound
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.LocalShiftedRicciSetEnergy

/-! Mixed harmonic forcing from first-coordinate energy oscillation and local gradient bounds. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff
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

/-- An actual compact cutoff converts the mixed Bochner identity into small
forcing from first-coordinate gradient-energy oscillation. The second coordinate
needs only its local gradient bound; no Hessian decay is an input for either function. -/
theorem integral_abs_mixed_laplacian_le_of_harmonic_cutoff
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
    (hhbound : ∀ x ∈ K, normGradSqFun g h x ≤ Bh) :
    let μ := riemannianVolumeMeasure I M g
    let L := fun x => |laplacian (LeviCivita g) g
      (fun y => g.inner y (gradFun g f y) (gradFun g h y)) x|
    IntegrableOn L S μ ∧ (∫ x in S, L x ∂μ) ≤
      D * t⁻¹ * (∫ x in K, |normGradSqFun g f x - c| ∂μ) +
        2 * κ * t⁻¹ * Bf * μ.real K + t * (D + 2 * κ) * Bh * μ.real K +
          κ * (Bf + Bh) * μ.real S := by
  dsimp only
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let Ef := normGradSqFun g f
  let Eh := normGradSqFun g h
  let Hf := fun x => normSq0S g x 2 (hessTensorAt g f x)
  let Hh := fun x => normSq0S g x 2 (hessTensorAt g h x)
  let Qf := fun x => ricciTensor g x (gradFun g f x) (gradFun g f x) + κ * Ef x
  let Qh := fun x => ricciTensor g x (gradFun g h x) (gradFun g h x) + κ * Eh x
  have hSK : S ⊆ K := by
    intro x hx
    apply hφK
    apply subset_tsupport φ
    change φ x ≠ 0
    rw [hφone hx]
    exact one_ne_zero
  have hRφ : ricciBoundedBelowOn g (tsupport φ) (-κ) :=
    fun x hx v => hRic x (hKU (hφK hx)) v
  have hEfi : IntegrableOn Ef K μ := integrableOn_inner_gradFun_of_contMDiffOn
    g hU hK hKU (subset_refl _) (hf.of_le (by simp)) (hf.of_le (by simp))
  have hEhi : IntegrableOn Eh K μ := integrableOn_inner_gradFun_of_contMDiffOn
    g hU hK hKU (subset_refl _) (hh.of_le (by simp)) (hh.of_le (by simp))
  have hEfb : (∫ x in K, Ef x ∂μ) ≤ Bf * μ.real K := by
    calc
      _ ≤ ∫ _ in K, Bf ∂μ := setIntegral_mono_on hEfi
        (continuousOn_const.integrableOn_compact hK) hK.measurableSet hfbound
      _ = _ := by
        simp only [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_comm]
  have hEhb : (∫ x in K, Eh x ∂μ) ≤ Bh * μ.real K := by
    calc
      _ ≤ ∫ _ in K, Bh ∂μ := setIntegral_mono_on hEhi
        (continuousOn_const.integrableOn_compact hK) hK.measurableSet hhbound
      _ = _ := by
        simp only [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_comm]
  have hEs : (∫ x in S, Ef x + Eh x ∂μ) ≤ (Bf + Bh) * μ.real S := by
    calc
      _ ≤ ∫ _ in S, Bf + Bh ∂μ := setIntegral_mono_on
        ((hEfi.add hEhi).mono_set hSK)
        ((continuousOn_const.integrableOn_compact hK).mono_set hSK) hS
        (fun x hx => add_le_add (hfbound x (hSK hx)) (hhbound x (hSK hx)))
      _ = _ := by
        simp only [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_comm]
  have hHfb := setIntegral_hessian_energy_le_of_contMDiffOn_harmonic_cutoff
    g hS hK hU hf hφ hφK hKU hφ0 hφ1 hφone hκ hΔ hfh hRφ c
  have hQfb := setIntegral_shifted_ricci_le_of_contMDiffOn_harmonic_cutoff
    g hS hK hU hf hφ hφK hKU hφ0 hφ1 hφone hκ hΔ hfh hRφ c
  have hHhb := setIntegral_hessian_energy_le_of_contMDiffOn_harmonic_cutoff
    g hS hK hU hh hφ hφK hKU hφ0 hφ1 hφone hκ hΔ hhh hRφ 0
  have hQhb := setIntegral_shifted_ricci_le_of_contMDiffOn_harmonic_cutoff
    g hS hK hU hh hφ hφK hKU hφ0 hφ1 hφone hκ hΔ hhh hRφ 0
  have hHfi : IntegrableOn Hf S μ :=
    integrableOn_normSq_hessTensorAt_of_contMDiffOn g hU hK hKU hSK hf
  have hHhi : IntegrableOn Hh S μ :=
    integrableOn_normSq_hessTensorAt_of_contMDiffOn g hU hK hKU hSK hh
  have hAf : (∫ x in S, Hf x + Qf x ∂μ) ≤
      D * (∫ x in K, |Ef x - c| ∂μ) + 2 * κ * Bf * μ.real K := by
    rw [integral_add hHfi hQfb.1]
    have he := add_le_add hHfb hQfb.2
    change _ ≤ D / 2 * (∫ x in K, |Ef x - c| ∂μ) + κ * (∫ x in K, Ef x ∂μ) +
      (D / 2 * (∫ x in K, |Ef x - c| ∂μ) + κ * (∫ x in K, Ef x ∂μ)) at he
    have hm := mul_le_mul_of_nonneg_left hEfb (show 0 ≤ 2 * κ by positivity)
    nlinarith
  have hAh : (∫ x in S, Hh x + Qh x ∂μ) ≤ (D + 2 * κ) * Bh * μ.real K := by
    rw [integral_add hHhi hQhb.1]
    have he := add_le_add hHhb hQhb.2
    change _ ≤ D / 2 * (∫ x in K, |Eh x - 0| ∂μ) + κ * (∫ x in K, Eh x ∂μ) +
      (D / 2 * (∫ x in K, |Eh x - 0| ∂μ) + κ * (∫ x in K, Eh x ∂μ)) at he
    have hEnonneg (x : M) : 0 ≤ Eh x := normGradSqFun_nonneg g h x
    simp only [sub_zero, abs_of_nonneg (hEnonneg _)] at he
    have hm := mul_le_mul_of_nonneg_left hEhb (show 0 ≤ D + 2 * κ by positivity)
    nlinarith
  have hb := integral_abs_laplacian_inner_gradFun_le_weighted_energies
    (μ := μ) g hS hK hU hSK hKU hf hh hfh hhh hκ ht hRic
  refine ⟨hb.1, hb.2.trans ?_⟩
  have hscaled := add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hAf (inv_nonneg.mpr ht.le))
    (mul_le_mul_of_nonneg_left hAh ht.le)) (mul_le_mul_of_nonneg_left hEs hκ)
  convert hscaled using 1
  dsimp only [Hf, Hh, Qf, Qh, Ef, Eh, μ]
  ring
end DifferentialGeometry
