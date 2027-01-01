/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.CurvatureModelBase

/-! Native model identities used by the complete genuine curvature consumers. -/
noncomputable section
open Bundle Set Manifold DifferentialGeometry ComplexManifold
open scoped TensorProduct ContDiff Manifold Topology BigOperators
open DifferentialGeometry.ComplexDifferential
open GlobalHermitianTensorPower GlobalHermitianTensorMetric
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity
open HermitianCurvatureGeometry HermitianCurvatureModels
namespace HermitianCurvatureCandidates
universe uE uM

/-- Different Gaussian weights realize the native binary tensor and negative off-diagonal value. -/
theorem binary_model : HermitianLineCurvatureOriginal.BinaryModel := by
  let : NormedAddCommGroup (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedAddCommGroupTensor ℂ ℂ ℂ
  let : NormedSpace ℂ (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedSpaceTensor ℂ ℂ ℂ
  let (x : Z) : TopologicalSpace (L x ⊗[ℂ] L x) :=
    Bundle.TensorProduct.tensorFiberTopology ℂ ℂ ℂ L L x
  let : TopologicalSpace
      (TotalSpace (ℂ ⊗[ℂ] ℂ) (fun x : Z => L x ⊗[ℂ] L x)) :=
    Bundle.TensorProduct.tensorTotalSpaceTop
      (𝕜 := ℂ) (B := Z) (F₁ := ℂ) (F₂ := ℂ) (E₁ := L) (E₂ := L)
  let : FiberBundle (ℂ ⊗[ℂ] ℂ) (fun x : Z => L x ⊗[ℂ] L x) :=
    Bundle.TensorProduct.fiberBundle
      (𝕜 := ℂ) (B := Z) (F₁ := ℂ) (F₂ := ℂ) (E₁ := L) (E₂ := L)
  let : VectorBundle ℂ (ℂ ⊗[ℂ] ℂ) (fun x : Z => L x ⊗[ℂ] L x) :=
    Bundle.TensorProduct.vectorBundle
      (𝕜 := ℂ) (B := Z) (F₁ := ℂ) (F₂ := ℂ) (E₁ := L) (E₂ := L)
  let : ContMDiffVectorBundle ∞ (ℂ ⊗[ℂ] ℂ)
      (fun x : Z => L x ⊗[ℂ] L x) 𝓘(ℂ, Z) :=
    (Bundle.TensorProduct.vectorPrebundle
      (𝕜 := ℂ) (B := Z) (F₁ := ℂ) (F₂ := ℂ)
      (E₁ := L) (E₂ := L)).contMDiffVectorBundle 𝓘(ℂ, Z)
  obtain ⟨rb, hgb⟩ := binary_contract_restricted (E := Z) (V := L) (W := L)
    (weightMetric 1 0) (expWeightedLineMetric_hermitian _ _)
    (weightMetric 2 1) (expWeightedLineMetric_hermitian _ _)
  let := rb
  obtain ⟨g, Rh, Rk, Rg, hRh, hRk, hRg, hhg, hsum, hpair, _hnorm⟩ := hgb
  refine ⟨rb, g, Rg, hRg, hhg, hpair, ?_, ?_⟩
  · intro z
    have he := congrArg (fun T : DifferentialForm 𝓘(ℝ, Z) Z 2 => T z) hsum
    have hw := congrArg₂ (fun S T : RealForm 1 2 => S + T)
      (weightMetric_curvature_value 1 0 Rh hRh.1 z)
      (weightMetric_curvature_value 2 1 Rk hRk.1 z)
    have hc : (1 : ℝ) • ddC q z + (2 : ℝ) • ddC q z = (3 : ℝ) • ddC q z := by
      rw [← add_smul]
      norm_num
    exact he.trans (hw.trans hc)
  · intro z
    have he := congrArg Complex.re (hpair z (1 : ℂ) Complex.I (1 : ℂ) Complex.I)
    simp only [weightMetric, expMetric_pair, star_one, one_mul, add_zero] at he
    change g.inner z ((1 : ℂ) ⊗ₜ[ℂ] 1) (Complex.I ⊗ₜ[ℂ] Complex.I) = _
    have hex : ((Real.exp (-q z) : ℂ) * Complex.I *
        ((Real.exp (-(2 * q z + 1)) : ℂ) * Complex.I)).re =
        -(Real.exp (-q z) * Real.exp (-(2 * q z + 1))) := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_sub, add_zero]
    rw [hex] at he
    simp only [complexPair] at he
    rw [he, ← Real.exp_add]
    congr 2
    ring
end HermitianCurvatureCandidates
