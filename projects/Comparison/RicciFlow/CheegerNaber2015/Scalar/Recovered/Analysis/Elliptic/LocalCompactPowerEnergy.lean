/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.CompactPositivePowerEnergy
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Manifold.PositiveSmoothExtension

/-! Actual compact power tests for functions positive and smooth only locally. -/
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

/-- The actual product with a cutoff is a smooth compact test, even if the
scalar is arbitrary outside the open domain. Both its mass and energy are controlled. -/
theorem local_cutoff_rpow_test_energy
    (g : SmoothRiemannianMetric I M) {f φ : M → ℝ} {K U : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hpos : ∀ x ∈ U, 0 < f x)
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφK : tsupport φ ⊆ K)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    {p κ G : ℝ} (hp : 2 ≤ p) (hκ : 0 ≤ κ)
    (hsub : ∀ x ∈ U, -κ * f x ≤ laplacian (LeviCivita g) g f x)
    (hgrad : ∀ x ∈ K, normGradSqFun g φ x ≤ G) :
    let ψ := fun x => φ x * f x ^ (p / 2)
    ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ K ∧
    (∀ x, 0 ≤ ψ x) ∧
    IntegrableOn (fun x => f x ^ p) K (riemannianVolumeMeasure I M g) ∧
    Integrable (normGradSqFun g ψ) (riemannianVolumeMeasure I M g) ∧
    (∫ x, ψ x ^ 2 ∂riemannianVolumeMeasure I M g) ≤
      ∫ x in K, f x ^ p ∂riemannianVolumeMeasure I M g ∧
    (∫ x, normGradSqFun g ψ x ∂riemannianVolumeMeasure I M g) ≤
      (G + p * κ / 2) * ∫ x in K, f x ^ p ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  obtain ⟨F, hF, hFp, hFeq⟩ := exists_positive_contMDiff_eq_near_closed
    hK.isClosed hU hKU hf hpos
  have hpF (q : ℝ) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => F x ^ q) := by
    intro x
    exact (Real.contDiffAt_rpow_const_of_ne (p := q) (hFp x).ne').comp_contMDiffAt (hF x)
  let ψ := fun x => φ x * f x ^ (p / 2)
  have heq : (fun x => φ x * F x ^ (p / 2)) = ψ := by
    funext x
    by_cases hx : x ∈ K
    · dsimp only [ψ]
      rw [(hFeq x hx).self_of_nhds]
    · have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun hh => hx (hφK hh))
      simp only [ψ, hz, zero_mul]
  have hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ := heq ▸ hφ.mul (hpF _)
  have hψK : tsupport ψ ⊆ K := tsupport_mul_subset_left.trans hφK
  have hψc : HasCompactSupport ψ := hK.of_isClosed_subset (isClosed_tsupport ψ) hψK
  have hψ0 (x) : 0 ≤ ψ x := by
    rw [← heq]
    exact mul_nonneg (hφ0 x) (Real.rpow_nonneg (hFp x).le _)
  have hW : IntegrableOn (fun x => f x ^ p) K μ := by
    apply ((hpF p).continuous.continuousOn.integrableOn_compact hK (μ := μ)).congr_fun
      _ hK.measurableSet
    intro x hx
    change F x ^ p = f x ^ p
    rw [(hFeq x hx).self_of_nhds]
  have hE : Integrable (normGradSqFun g ψ) μ :=
    (normGradSqFun_contMDiff g hψ).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_normGradSqFun g hψc)
  refine ⟨hψ, hψc, hψK, hψ0, hW, hE, ?_, ?_⟩
  · have he : (∫ x, ψ x ^ 2 ∂μ) = ∫ x in K, ψ x ^ 2 ∂μ := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun hh => hx (hψK hh))]
      norm_num
    rw [he]
    apply setIntegral_mono_on
      ((hψ.continuous.pow 2).continuousOn.integrableOn_compact hK) hW hK.measurableSet
    intro x hx
    have hsq : (f x ^ (p / 2)) ^ 2 = f x ^ p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos x (hKU hx)).le]
      congr 1
      ring
    change (φ x * f x ^ (p / 2)) ^ 2 ≤ f x ^ p
    rw [mul_pow, hsq]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (hpos x (hKU hx)).le _)
      (by nlinarith only [hφ0 x, hφ1 x])
  · have hb := integral_normGradSq_cutoff_rpow_le g hF hFp hφ hK hφK hφ0 hφ1 hp hκ
      (fun x hx => by
        have he := hFeq x (hφK hx)
        rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g hF.contMDiffAt
          (hf.contMDiffAt (hU.mem_nhds (hKU (hφK hx)))) he, he.self_of_nhds]
        exact hsub x (hKU (hφK hx))) hgrad
    rw [heq] at hb
    have hm : (∫ x in K, F x ^ p ∂μ) = ∫ x in K, f x ^ p ∂μ := by
      apply setIntegral_congr_fun hK.measurableSet
      intro x hx
      change F x ^ p = f x ^ p
      rw [(hFeq x hx).self_of_nhds]
    change (∫ x, normGradSqFun g ψ x ∂μ) ≤ (G + p * κ / 2) * ∫ x in K, F x ^ p ∂μ at hb
    rwa [hm] at hb
end DifferentialGeometry
