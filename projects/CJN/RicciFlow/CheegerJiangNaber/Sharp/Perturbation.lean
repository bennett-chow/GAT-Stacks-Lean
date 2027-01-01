/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Operator.JetYoung
import RicciFlow.CheegerJiangNaber.Sharp.PoissonCoordinates

/-! The scalar energy perturbation used in sharp decay arguments. The Ricci
correction is retained and the principal coefficient can approach one. -/

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Riemannian.BonnetMyers
open Geometry.Curvature Tensor0SBundle RicciFlow.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Local smoothness and the actual lower Ricci bound give the weighted
perturbation estimate for scalar functions. -/
theorem sharpScalarEnergy_add_le_young (g : SmoothRiemannianMetric I M)
    {n : ℕ} (hn : 1 ≤ n) (δ : ℝ)
    (hRic : RicciBoundedBelow g (-((n : ℝ) - 1) * δ ^ 2))
    {ε : ℝ} (hε : 0 < ε) {f h : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U)
    {y : M} (hy : y ∈ U) :
    sharpScalarEnergy g n δ (fun z => f z + h z) y ≤
      (1 + ε) * sharpScalarEnergy g n δ f y +
        (1 + ε⁻¹) * sharpScalarEnergy g n δ h y := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hκ : 0 ≤ ((n : ℝ) - 1) * δ ^ 2 := mul_nonneg (sub_nonneg.mpr hn') (sq_nonneg δ)
  have hH := hessTensorAt_affine_two_on g 1 1 0 hU hf hh hy
  have hG := gradFun_affine_two g 1 1 0
    ((hf.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
    ((hh.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
  simp only [one_mul, add_zero, one_smul] at hH hG
  unfold sharpScalarEnergy
  rw [hH, hG]
  exact correctedJetEnergy_add_le_young g hκ (by simpa only [neg_mul] using hRic)
    hε y _ _ _ _

/-- The concrete principal coefficient used in the sharp Hessian-decay proof.
This is the algebraic perturbation step, not the spectral/geometric decay theorem. -/
theorem sharpScalarEnergy_add_le_smallLoss (g : SmoothRiemannianMetric I M)
    {n : ℕ} (hn : 1 ≤ n) (δ : ℝ)
    (hRic : RicciBoundedBelow g (-((n : ℝ) - 1) * δ ^ 2))
    {f h : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U)
    {y : M} (hy : y ∈ U) :
    sharpScalarEnergy g n δ (fun z => f z + h z) y ≤
      (1001 / 1000 : ℝ) * sharpScalarEnergy g n δ f y +
        1001 * sharpScalarEnergy g n δ h y := by
  have he := sharpScalarEnergy_add_le_young g hn δ hRic
    (by norm_num : (0 : ℝ) < 1 / 1000) hU hf hh hy
  norm_num at he ⊢
  exact he

/-- Adding an error potential preserves the metric offset in the principal
Poisson energy. The error contributes its unshifted full scalar energy. -/
theorem sharpPoissonEnergy_add_le_young (g : SmoothRiemannianMetric I M)
    {n : ℕ} (hn : 1 ≤ n) (δ : ℝ)
    (hRic : RicciBoundedBelow g (-((n : ℝ) - 1) * δ ^ 2))
    {ε : ℝ} (hε : 0 < ε) {f h : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U)
    {y : M} (hy : y ∈ U) :
    sharpPoissonEnergy g n δ (fun z => f z + h z) y ≤
      (1 + ε) * sharpPoissonEnergy g n δ f y +
        (1 + ε⁻¹) * sharpScalarEnergy g n δ h y := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hκ : 0 ≤ ((n : ℝ) - 1) * δ ^ 2 := mul_nonneg (sub_nonneg.mpr hn') (sq_nonneg δ)
  have hH := hessTensorAt_affine_two_on g 1 1 0 hU hf hh hy
  have hG := gradFun_affine_two g 1 1 0
    ((hf.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
    ((hh.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
  simp only [one_mul, add_zero, one_smul] at hH hG
  unfold sharpPoissonEnergy sharpScalarEnergy
  rw [hH, hG, show hessTensorAt g f y + hessTensorAt g h y -
    (2 : ℝ) • metricTensor0S g y =
      (hessTensorAt g f y - (2 : ℝ) • metricTensor0S g y) +
        hessTensorAt g h y by abel]
  exact correctedJetEnergy_add_le_young g hκ (by simpa only [neg_mul] using hRic)
    hε y _ _ _ _

end CheegerJiangNaber
