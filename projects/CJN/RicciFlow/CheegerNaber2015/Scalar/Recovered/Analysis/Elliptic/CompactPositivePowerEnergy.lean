/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Integration.CompactProductEnergy
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.PositivePowerSubsolution

/-! Energy of the actual compactly supported power test for Sobolev iteration. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Tensor0SBundle
  Integral.Measure Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The gradient energy of the cutoff times the half power is bounded by the
power mass, with linear dependence on the exponent. -/
theorem integral_normGradSq_cutoff_rpow_le
    (g : SmoothRiemannianMetric I M) {f φ : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hpos : ∀ x, 0 < f x)
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) {K : Set M}
    (hK : IsCompact K) (hφK : tsupport φ ⊆ K)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    {p κ G : ℝ} (hp : 2 ≤ p) (hκ : 0 ≤ κ)
    (hsub : ∀ x ∈ tsupport φ, -κ * f x ≤ laplacian (LeviCivita g) g f x)
    (hgrad : ∀ x ∈ K, normGradSqFun g φ x ≤ G) :
    (∫ x, normGradSqFun g (fun y => φ y * f y ^ (p / 2)) x
      ∂riemannianVolumeMeasure I M g) ≤
      (G + p * κ / 2) * ∫ x in K, f x ^ p ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let v := fun x => f x ^ (p / 2)
  have hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ v := by
    intro x
    exact (Real.contDiffAt_rpow_const_of_ne (p := p / 2) (hpos x).ne').comp_contMDiffAt (hf x)
  have hv0 (x) : 0 ≤ v x := Real.rpow_nonneg (hpos x).le _
  have hvsq (x) : v x ^ 2 = f x ^ p := by
    dsimp only [v]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos x).le]
    congr 1
    ring
  have hφc : HasCompactSupport φ := hK.of_isClosed_subset (isClosed_tsupport φ) hφK
  have hzero (x : M) (hx : x ∉ K) : φ x = 0 ∧ normGradSqFun g φ x = 0 := by
    have hxφ : x ∉ tsupport φ := fun hh => hx (hφK hh)
    exact ⟨image_eq_zero_of_notMem_tsupport hxφ, image_eq_zero_of_notMem_tsupport
      (fun hh => hxφ (tsupport_normGradSqFun_subset g φ hh))⟩
  have hleft : (∫ x, φ x ^ 2 * v x * ΔG g ⟨v, hv⟩ x ∂μ) =
      ∫ x in K, φ x ^ 2 * v x * ΔG g ⟨v, hv⟩ x ∂μ := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [(hzero x hx).1]
    ring
  have hright : (∫ x, v x ^ 2 * normGradSqFun g φ x ∂μ) =
      ∫ x in K, v x ^ 2 * normGradSqFun g φ x ∂μ := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [(hzero x hx).2, mul_zero]
  have hLi : IntegrableOn (fun x => φ x ^ 2 * v x * ΔG g ⟨v, hv⟩ x) K μ :=
    (((hφ.continuous.pow 2).mul hv.continuous).mul
      (Δ_g_contMDiff g ⟨v, hv⟩).continuous).continuousOn.integrableOn_compact hK
  have hRi : IntegrableOn (fun x => v x ^ 2 * normGradSqFun g φ x) K μ :=
    ((hv.continuous.pow 2).mul
      (normGradSqFun_contMDiff g hφ).continuous).continuousOn.integrableOn_compact hK
  have hWi : IntegrableOn (fun x => f x ^ p) K μ := by
    have hv2i : IntegrableOn (fun x => v x ^ 2) K μ :=
      (hv.continuous.pow 2).continuousOn.integrableOn_compact hK
    simpa only [hvsq] using hv2i
  have hpoint (x : M) (hx : x ∈ K) :
      -(φ x ^ 2 * v x * ΔG g ⟨v, hv⟩ x) + v x ^ 2 * normGradSqFun g φ x ≤
        (G + p * κ / 2) * f x ^ p := by
    have hG := mul_le_mul_of_nonneg_left (hgrad x hx) (sq_nonneg (v x))
    have hφsq : φ x ^ 2 ≤ 1 := by nlinarith only [hφ0 x, hφ1 x]
    have hc : 0 ≤ p * κ / 2 := by positivity
    have hΔb : -(φ x ^ 2 * v x * ΔG g ⟨v, hv⟩ x) ≤ p * κ / 2 * v x ^ 2 := by
      by_cases hxφ : x ∈ tsupport φ
      · have hh := neg_mul_rpow_le_laplacian_rpow g isOpen_univ hf.contMDiffOn
          (mem_univ x) (hpos x) (by linarith : 1 ≤ p / 2) (hsub x hxφ)
        rw [laplacian_levi_eq g hv x] at hh
        have ht := mul_le_mul_of_nonneg_left hh (mul_nonneg (sq_nonneg (φ x)) (hv0 x))
        have hs := mul_le_mul_of_nonneg_right hφsq (mul_nonneg hc (sq_nonneg (v x)))
        change -(p / 2 * κ) * v x ≤ ΔG g ⟨v, hv⟩ x at hh
        dsimp only [v] at ht
        nlinarith only [ht, hs]
      · rw [image_eq_zero_of_notMem_tsupport hxφ]
        nlinarith only [mul_nonneg hc (sq_nonneg (v x))]
    rw [← hvsq]
    nlinarith only [hG, hΔb]
  have hi := setIntegral_mono_on (hLi.neg.add hRi) (hWi.const_mul _) hK.measurableSet hpoint
  simp only [Pi.add_apply, Pi.neg_apply] at hi
  have hsplit := integral_add hLi.neg hRi
  simp only [Pi.neg_apply] at hsplit
  rw [hsplit, integral_neg, integral_const_mul] at hi
  have he := integral_normGradSq_mul_eq g hv hφ hφc
  change (∫ x, normGradSqFun g (fun y => φ y * v y) x ∂μ) =
    -(∫ x, φ x ^ 2 * v x * ΔG g ⟨v, hv⟩ x ∂μ) +
      ∫ x, v x ^ 2 * normGradSqFun g φ x ∂μ at he
  rw [hleft, hright] at he
  exact he.le.trans hi
end DifferentialGeometry
