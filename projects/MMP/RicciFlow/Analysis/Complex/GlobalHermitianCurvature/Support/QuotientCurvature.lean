/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.BinaryFactorCurvature

/-! Curvature of the genuine binary Hermitian metric. -/
noncomputable section
open Bundle Set Manifold DifferentialGeometry ComplexManifold
open scoped TensorProduct ContDiff Manifold Topology BigOperators
open DifferentialGeometry.ComplexDifferential
open GlobalHermitianTensorPower GlobalHermitianTensorMetric
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity
open HermitianCurvatureGeometry
open FCapacityPotentialRicciFlowProof FCapacityReferenceVolumeRicciProof
namespace HermitianCurvatureCandidates
universe uE uM uV uW uA
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
/-- The real smooth structure inherited from the given complex manifold. -/
local instance quotientRealManifold : IsManifold 𝓘(ℝ, E) ∞ M :=
  HermitianCurvatureGeometry.compatibleRealIsManifold
variable {V : M → Type uV} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]
  {W : M → Type uW} [TopologicalSpace (TotalSpace ℂ W)]
  [∀ x, TopologicalSpace (W x)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℂ (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℂ (W x)] [∀ x, ContinuousConstSMul ℝ (W x)]
  [FiberBundle ℂ W] [VectorBundle ℂ ℂ W] [VectorBundle ℝ ℂ W]
  [ContMDiffVectorBundle ∞ ℂ W 𝓘(ℂ, E)]

variable {A : M → Type uA} [TopologicalSpace (TotalSpace ℂ A)]
  [∀ x, TopologicalSpace (A x)] [∀ x, AddCommGroup (A x)]
  [∀ x, Module ℂ (A x)] [∀ x, Module ℝ (A x)]
  [∀ x, IsScalarTower ℝ ℂ (A x)] [∀ x, IsTopologicalAddGroup (A x)]
  [∀ x, ContinuousSMul ℂ (A x)] [∀ x, ContinuousConstSMul ℝ (A x)]
  [FiberBundle ℂ A] [VectorBundle ℂ ℂ A] [VectorBundle ℝ ℂ A]
  [ContMDiffVectorBundle ∞ ℂ A 𝓘(ℂ, E)]

/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance quotientTensorNorm : NormedAddCommGroup (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedAddCommGroupTensor ℂ ℂ ℂ
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance quotientTensorSpace : NormedSpace ℂ (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedSpaceTensor ℂ ℂ ℂ
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance quotientFiberTopology (x : M) : TopologicalSpace (V x ⊗[ℂ] W x) :=
    Bundle.TensorProduct.tensorFiberTopology ℂ ℂ ℂ V W x
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance quotientTotalTopology : TopologicalSpace
      (TotalSpace (ℂ ⊗[ℂ] ℂ) (fun x : M => V x ⊗[ℂ] W x)) :=
    Bundle.TensorProduct.tensorTotalSpaceTop
      (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ) (E₁ := V) (E₂ := W)
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance quotientFiberBundle : FiberBundle (ℂ ⊗[ℂ] ℂ) (fun x : M => V x ⊗[ℂ] W x) :=
    Bundle.TensorProduct.fiberBundle
      (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ) (E₁ := V) (E₂ := W)
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance quotientComplexBundle : VectorBundle ℂ (ℂ ⊗[ℂ] ℂ) (fun x : M => V x ⊗[ℂ] W x) :=
    Bundle.TensorProduct.vectorBundle
      (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ) (E₁ := V) (E₂ := W)
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance quotientComplexSmooth : ContMDiffVectorBundle ∞ (ℂ ⊗[ℂ] ℂ)
      (fun x : M => V x ⊗[ℂ] W x) 𝓘(ℂ, E) :=
    (Bundle.TensorProduct.vectorPrebundle
      (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ)
      (E₁ := V) (E₂ := W)).contMDiffVectorBundle 𝓘(ℂ, E)

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℂ (W x)]
  [∀ x, ContinuousConstSMul ℝ (W x)] [∀ x, IsTopologicalAddGroup (A x)]
  [∀ x, ContinuousSMul ℂ (A x)] [∀ x, ContinuousConstSMul ℝ (A x)] in
/-- The original V⊗W≃A^m factorization produces the actual quotient curvature law. -/
theorem quotient_contract_restricted :
    HermitianLineCurvatureOriginal.QuotientContract (E := E) (V := V) (W := W) (A := A) := by
  intro m _hm
  let G := sharedPowerGeometry (E := E) (V := A) m
  let (x : M) := G.fiberTop x
  let := G.totalTop
  let (x : M) := G.addTop x
  let (x : M) := G.complexScalar x
  let (x : M) := G.realScalar x
  let (x : M) := G.t2 x
  let := G.fiberBundle
  let := G.complexBundle
  let := G.realBundle
  let := G.complexSmooth
  let := G.realSmooth
  dsimp only
  intro Φ hΦ _hΦinv h k a hh hk ha
  let target := canonicalPowerMetric m a ha
  have ht : IsHermitian target := canonicalPowerMetric_hermitian m a ha
  obtain ⟨c, h', hc, hcp, hh', hi, hp⟩ := binary_factor_adjustment
    (A := GlobalHermitianTensorPower.PowerFiber (V := A) m) Φ hΦ h k target hh hk ht
  obtain ⟨Ra, hRa, _⟩ := canonical_contract_restricted (E := E) (F := ℂ) (V := A)
    (by simp) a ha
  obtain ⟨Rh, hRh, _⟩ := canonical_contract_restricted (E := E) (F := ℂ) (V := V)
    (by simp) h' hh'
  obtain ⟨Rk, hRk, _⟩ := canonical_contract_restricted (E := E) (F := ℂ) (V := W)
    (by simp) k hk
  have hRt := canonicalPowerMetric_curvature m a ha Ra hRa
  refine ⟨c, h', Rh, Rk, Ra, hc, hcp, hh', hi, hRh, hRk, hRa, ?_, hp⟩
  exact binary_factor_curvature Φ hΦ h' k target hh' hk Rh Rk ((m : ℝ) • Ra)
    hRh.1 hRk.1 hRt.1 hp
end HermitianCurvatureCandidates
