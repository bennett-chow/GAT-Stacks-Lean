/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentChiralNativeEmbedding

/-! # Completed chiral operators retain the original native bundle Dirac maps -/
public section
noncomputable section
open Bundle
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)
local instance nativeChiralAgreementBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance nativeChiralAgreementVector : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle
local instance nativeChiralAgreementReal : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance nativeChiralAgreementSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance nativeChiralAgreementAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance nativeChiralAgreementSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance nativeChiralAgreementChiralBundle (r : ℂ) :
    FiberBundle E(r) (s.chiralSpinorCore r).Fiber := s.chiralSpinorSmoothAtlas r
local instance nativeChiralAgreementChiralVector (r : ℂ) :
    VectorBundle ℂ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_vectorBundle r
local instance nativeChiralAgreementChiralReal (r : ℂ) :
    VectorBundle ℝ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_realVectorBundle r
local instance nativeChiralAgreementChiralAdd (r : ℂ) (x : M) :
    IsTopologicalAddGroup ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup E(r))
local instance nativeChiralAgreementChiralSMul (r : ℂ) (x : M) :
    ContinuousSMul ℝ ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ E(r))

local instance nativePositiveAgreementSmooth :
    ContMDiffVectorBundle ∞ E(1) (s.chiralSpinorCore 1).Fiber I :=
  s.positiveSpinorSmoothAtlas_contMDiffVectorBundle
local instance nativeNegativeAgreementSmooth :
    ContMDiffVectorBundle ∞ E(-1) (s.chiralSpinorCore (-1)).Fiber I :=
  s.negativeSpinorSmoothAtlas_contMDiffVectorBundle

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

/-- The completed chiral Dirac map agrees literally with the previously proved
original smooth chiral bundle operator; its smooth output is derived. -/
theorem positiveSpinorH1Dirac_embedding
    (φ : ContMDiffSection I E(1) ∞ (s.chiralSpinorCore (1)).Fiber) :
    s.positiveSpinorH1Dirac (s.positiveSpinorH1Embedding φ) =
      s.negativeSpinorL2Embedding
        ⟨s.positiveSpinorDirac φ, s.contMDiff_positiveSpinorDirac φ φ.contMDiff⟩ := by
  let ψ : s.SmoothSpinorH1 := s.nativePositiveSpinorInclusion φ
  let dφ : ContMDiffSection I E(-1) ∞ (s.chiralSpinorCore (-1)).Fiber :=
    ⟨s.positiveSpinorDirac φ, s.contMDiff_positiveSpinorDirac φ φ.contMDiff⟩
  apply Subtype.ext
  calc
    _ = s.spinorH1Dirac (s.spinorH1Embedding ψ) := by
      rw [s.positiveSpinorH1Dirac_apply, s.positiveSpinorH1Embedding_apply]
    _ = s.spinorL2Embedding (s.smoothSpinorH1Dirac ψ) := s.spinorH1Dirac_embedding ψ
    _ = (s.negativeSpinorL2Embedding dφ : s.SpinorL2) := by
      rw [s.negativeSpinorL2Embedding_apply]
      apply congrArg s.spinorL2Embedding
      apply ContMDiffSection.ext
      intro x
      exact congrArg (fun z : s.spinorCore.TotalSpace => (id (α := S) z.2))
        (s.positiveSpinorDirac_inclusion x φ
          ((φ.contMDiff x).mdifferentiableAt (by simp))).symm

/-- The completed chiral domain realization is the original native inclusion. -/
theorem positiveSpinorH1ToL2_embedding
    (φ : ContMDiffSection I E(1) ∞ (s.chiralSpinorCore (1)).Fiber) :
    s.positiveSpinorH1ToL2 (s.positiveSpinorH1Embedding φ) =
      s.positiveSpinorL2Embedding φ := by
  let ψ : s.SmoothSpinorH1 := s.nativePositiveSpinorInclusion φ
  apply Subtype.ext
  calc
    _ = s.spinorH1ToL2 (s.spinorH1Embedding ψ) := by
      rw [s.positiveSpinorH1ToL2_apply, s.positiveSpinorH1Embedding_apply]
    _ = s.spinorL2Embedding (s.smoothSpinorH1ToL2 ψ) := s.spinorH1ToL2_embedding ψ
    _ = (s.positiveSpinorL2Embedding φ : s.SpinorL2) :=
      (s.positiveSpinorL2Embedding_apply φ).symm

/-- The completed chiral Dirac map agrees literally with the previously proved
original smooth chiral bundle operator; its smooth output is derived. -/
theorem negativeSpinorH1Dirac_embedding
    (φ : ContMDiffSection I E(-1) ∞ (s.chiralSpinorCore (-1)).Fiber) :
    s.negativeSpinorH1Dirac (s.negativeSpinorH1Embedding φ) =
      s.positiveSpinorL2Embedding
        ⟨s.negativeSpinorDirac φ, s.contMDiff_negativeSpinorDirac φ φ.contMDiff⟩ := by
  let ψ : s.SmoothSpinorH1 := s.nativeNegativeSpinorInclusion φ
  let dφ : ContMDiffSection I E(1) ∞ (s.chiralSpinorCore (1)).Fiber :=
    ⟨s.negativeSpinorDirac φ, s.contMDiff_negativeSpinorDirac φ φ.contMDiff⟩
  apply Subtype.ext
  calc
    _ = s.spinorH1Dirac (s.spinorH1Embedding ψ) := by
      rw [s.negativeSpinorH1Dirac_apply, s.negativeSpinorH1Embedding_apply]
    _ = s.spinorL2Embedding (s.smoothSpinorH1Dirac ψ) := s.spinorH1Dirac_embedding ψ
    _ = (s.positiveSpinorL2Embedding dφ : s.SpinorL2) := by
      rw [s.positiveSpinorL2Embedding_apply]
      apply congrArg s.spinorL2Embedding
      apply ContMDiffSection.ext
      intro x
      exact congrArg (fun z : s.spinorCore.TotalSpace => (id (α := S) z.2))
        (s.negativeSpinorDirac_inclusion x φ
          ((φ.contMDiff x).mdifferentiableAt (by simp))).symm

/-- The completed chiral domain realization is the original native inclusion. -/
theorem negativeSpinorH1ToL2_embedding
    (φ : ContMDiffSection I E(-1) ∞ (s.chiralSpinorCore (-1)).Fiber) :
    s.negativeSpinorH1ToL2 (s.negativeSpinorH1Embedding φ) =
      s.negativeSpinorL2Embedding φ := by
  let ψ : s.SmoothSpinorH1 := s.nativeNegativeSpinorInclusion φ
  apply Subtype.ext
  calc
    _ = s.spinorH1ToL2 (s.spinorH1Embedding ψ) := by
      rw [s.negativeSpinorH1ToL2_apply, s.negativeSpinorH1Embedding_apply]
    _ = s.spinorL2Embedding (s.smoothSpinorH1ToL2 ψ) := s.spinorH1ToL2_embedding ψ
    _ = (s.negativeSpinorL2Embedding φ : s.SpinorL2) :=
      (s.negativeSpinorL2Embedding_apply φ).symm

end Smoothability.TangentSpinLift
