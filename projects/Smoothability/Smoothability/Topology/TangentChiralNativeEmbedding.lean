/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorChiralOperators

/-! # Original smooth chiral bundle sections are dense in the actual completed sectors -/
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
local instance nativeChiralEmbedBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance nativeChiralEmbedVector : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle
local instance nativeChiralEmbedReal : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance nativeChiralEmbedSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance nativeChiralEmbedAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance nativeChiralEmbedSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance nativeChiralEmbedChiralBundle (r : ℂ) :
    FiberBundle E(r) (s.chiralSpinorCore r).Fiber := s.chiralSpinorSmoothAtlas r
local instance nativeChiralEmbedChiralVector (r : ℂ) :
    VectorBundle ℂ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_vectorBundle r
local instance nativeChiralEmbedChiralReal (r : ℂ) :
    VectorBundle ℝ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_realVectorBundle r
local instance nativeChiralEmbedChiralAdd (r : ℂ) (x : M) :
    IsTopologicalAddGroup ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup E(r))
local instance nativeChiralEmbedChiralSMul (r : ℂ) (x : M) :
    ContinuousSMul ℝ ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ E(r))

local instance nativePositiveEmbedSmooth :
    ContMDiffVectorBundle ∞ E(1) (s.chiralSpinorCore 1).Fiber I :=
  s.positiveSpinorSmoothAtlas_contMDiffVectorBundle
local instance nativeNegativeEmbedSmooth :
    ContMDiffVectorBundle ∞ E(-1) (s.chiralSpinorCore (-1)).Fiber I :=
  s.negativeSpinorSmoothAtlas_contMDiffVectorBundle

/-- Actual smooth chiral-bundle inclusion, with smoothness derived from the original total map. -/
@[expose] def nativePositiveSpinorInclusion :
    ContMDiffSection I E(1) ∞ (s.chiralSpinorCore (1)).Fiber →ₗ[ℂ]
      ContMDiffSection I S ∞ s.spinorCore.Fiber where
  toFun φ := ⟨fun x => (s.chiralSpinorInclusion (1) ⟨x, φ x⟩).2,
    s.contMDiff_positiveSpinorInclusion.comp φ.contMDiff⟩
  map_add' φ ψ := by apply ContMDiffSection.ext; intro x; rfl
  map_smul' z φ := by apply ContMDiffSection.ext; intro x; rfl

/-- Actual smooth bundle projection retains its original chiral section carrier. -/
@[expose] def nativePositiveSpinorProjection :
    ContMDiffSection I S ∞ s.spinorCore.Fiber →ₗ[ℂ]
      ContMDiffSection I E(1) ∞ (s.chiralSpinorCore (1)).Fiber where
  toFun ψ := ⟨fun x => (s.positiveSpinorProjection ⟨x, ψ x⟩).2,
    s.contMDiff_positiveSpinorProjection.comp ψ.contMDiff⟩
  map_add' ψ φ := by
    apply ContMDiffSection.ext
    exact fun x => positiveChiralProjection.map_add (ψ x) (φ x)
  map_smul' z ψ := by
    apply ContMDiffSection.ext
    exact fun x => positiveChiralProjection.map_smul z (ψ x)

/-- Inclusion of the actual smooth chiral projection is the accepted full native projection. -/
theorem nativePositiveSpinorInclusion_projection (ψ : ContMDiffSection I S ∞ s.spinorCore.Fiber) :
    s.nativePositiveSpinorInclusion (s.nativePositiveSpinorProjection ψ) =
      s.nativeSpinorPositive ψ := rfl

/-- An actual smooth section of the chiral bundle is fixed by the full native projection. -/
theorem nativeSpinorPositive_inclusion
    (φ : ContMDiffSection I E(1) ∞ (s.chiralSpinorCore (1)).Fiber) :
    s.nativeSpinorPositive (s.nativePositiveSpinorInclusion φ) =
      s.nativePositiveSpinorInclusion φ := by
  apply ContMDiffSection.ext
  exact fun x => congrArg Subtype.val (positiveChiralProjection_self (φ x))

/-- Actual smooth chiral-bundle inclusion, with smoothness derived from the original total map. -/
@[expose] def nativeNegativeSpinorInclusion :
    ContMDiffSection I E(-1) ∞ (s.chiralSpinorCore (-1)).Fiber →ₗ[ℂ]
      ContMDiffSection I S ∞ s.spinorCore.Fiber where
  toFun φ := ⟨fun x => (s.chiralSpinorInclusion (-1) ⟨x, φ x⟩).2,
    s.contMDiff_negativeSpinorInclusion.comp φ.contMDiff⟩
  map_add' φ ψ := by apply ContMDiffSection.ext; intro x; rfl
  map_smul' z φ := by apply ContMDiffSection.ext; intro x; rfl

/-- Actual smooth bundle projection retains its original chiral section carrier. -/
@[expose] def nativeNegativeSpinorProjection :
    ContMDiffSection I S ∞ s.spinorCore.Fiber →ₗ[ℂ]
      ContMDiffSection I E(-1) ∞ (s.chiralSpinorCore (-1)).Fiber where
  toFun ψ := ⟨fun x => (s.negativeSpinorProjection ⟨x, ψ x⟩).2,
    s.contMDiff_negativeSpinorProjection.comp ψ.contMDiff⟩
  map_add' ψ φ := by
    apply ContMDiffSection.ext
    exact fun x => negativeChiralProjection.map_add (ψ x) (φ x)
  map_smul' z ψ := by
    apply ContMDiffSection.ext
    exact fun x => negativeChiralProjection.map_smul z (ψ x)

/-- Inclusion of the actual smooth chiral projection is the accepted full native projection. -/
theorem nativeNegativeSpinorInclusion_projection (ψ : ContMDiffSection I S ∞ s.spinorCore.Fiber) :
    s.nativeNegativeSpinorInclusion (s.nativeNegativeSpinorProjection ψ) =
      s.nativeSpinorNegative ψ := rfl

/-- An actual smooth section of the chiral bundle is fixed by the full native projection. -/
theorem nativeSpinorNegative_inclusion
    (φ : ContMDiffSection I E(-1) ∞ (s.chiralSpinorCore (-1)).Fiber) :
    s.nativeSpinorNegative (s.nativeNegativeSpinorInclusion φ) =
      s.nativeNegativeSpinorInclusion φ := by
  apply ContMDiffSection.ext
  exact fun x => congrArg Subtype.val (negativeChiralProjection_self (φ x))

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

/-- The original smooth positive bundle sections embed in the actual L2 chiral sector. -/
@[expose] def positiveSpinorL2Embedding :
    ContMDiffSection I E(1) ∞ (s.chiralSpinorCore (1)).Fiber →ₗ[ℂ]
      s.spinorL2PositiveSubspace :=
  s.spinorL2PositiveProjection.toLinearMap.comp
    (s.spinorL2Embedding.toLinearMap.comp s.nativePositiveSpinorInclusion)

/-- This embedding uses the exact original full native inclusion and original completion. -/
theorem positiveSpinorL2Embedding_apply
    (φ : ContMDiffSection I E(1) ∞ (s.chiralSpinorCore (1)).Fiber) :
    (s.positiveSpinorL2Embedding φ : s.SpinorL2) =
      s.spinorL2Embedding (s.nativePositiveSpinorInclusion φ) := by
  let ψ : s.SmoothSpinorL2 := s.nativePositiveSpinorInclusion φ
  change s.spinorL2Positive (s.spinorL2Embedding ψ) = s.spinorL2Embedding ψ
  exact (s.spinorL2Positive_embedding ψ).trans
    (congrArg s.spinorL2Embedding (s.nativeSpinorPositive_inclusion φ))

/-- The actual smooth chiral bundle sections are dense in the original completed sector. -/
theorem denseRange_positiveSpinorL2Embedding :
    DenseRange s.positiveSpinorL2Embedding := by
  apply s.denseRange_spinorL2PositiveProjection_embedding.mono
  rintro _ ⟨ψ, rfl⟩
  refine ⟨s.nativePositiveSpinorProjection (s.toSpinorSection ψ), ?_⟩
  apply Subtype.ext
  rw [s.positiveSpinorL2Embedding_apply, s.spinorL2PositiveProjection_apply,
    s.spinorL2Positive_embedding]
  rfl

/-- The original smooth negative bundle sections embed in the actual L2 chiral sector. -/
@[expose] def negativeSpinorL2Embedding :
    ContMDiffSection I E(-1) ∞ (s.chiralSpinorCore (-1)).Fiber →ₗ[ℂ]
      s.spinorL2NegativeSubspace :=
  s.spinorL2NegativeProjection.toLinearMap.comp
    (s.spinorL2Embedding.toLinearMap.comp s.nativeNegativeSpinorInclusion)

/-- This embedding uses the exact original full native inclusion and original completion. -/
theorem negativeSpinorL2Embedding_apply
    (φ : ContMDiffSection I E(-1) ∞ (s.chiralSpinorCore (-1)).Fiber) :
    (s.negativeSpinorL2Embedding φ : s.SpinorL2) =
      s.spinorL2Embedding (s.nativeNegativeSpinorInclusion φ) := by
  let ψ : s.SmoothSpinorL2 := s.nativeNegativeSpinorInclusion φ
  change s.spinorL2Negative (s.spinorL2Embedding ψ) = s.spinorL2Embedding ψ
  exact (s.spinorL2Negative_embedding ψ).trans
    (congrArg s.spinorL2Embedding (s.nativeSpinorNegative_inclusion φ))

/-- The actual smooth chiral bundle sections are dense in the original completed sector. -/
theorem denseRange_negativeSpinorL2Embedding :
    DenseRange s.negativeSpinorL2Embedding := by
  apply s.denseRange_spinorL2NegativeProjection_embedding.mono
  rintro _ ⟨ψ, rfl⟩
  refine ⟨s.nativeNegativeSpinorProjection (s.toSpinorSection ψ), ?_⟩
  apply Subtype.ext
  rw [s.negativeSpinorL2Embedding_apply, s.spinorL2NegativeProjection_apply,
    s.spinorL2Negative_embedding]
  rfl

/-- The original smooth positive bundle sections embed in the actual H1 chiral sector. -/
@[expose] def positiveSpinorH1Embedding :
    ContMDiffSection I E(1) ∞ (s.chiralSpinorCore (1)).Fiber →ₗ[ℂ]
      s.spinorH1PositiveSubspace :=
  s.spinorH1PositiveProjection.toLinearMap.comp
    (s.spinorH1Embedding.toLinearMap.comp s.nativePositiveSpinorInclusion)

/-- This embedding uses the exact original full native inclusion and original completion. -/
theorem positiveSpinorH1Embedding_apply
    (φ : ContMDiffSection I E(1) ∞ (s.chiralSpinorCore (1)).Fiber) :
    (s.positiveSpinorH1Embedding φ : s.SpinorH1) =
      s.spinorH1Embedding (s.nativePositiveSpinorInclusion φ) := by
  let ψ : s.SmoothSpinorH1 := s.nativePositiveSpinorInclusion φ
  change s.spinorH1Positive (s.spinorH1Embedding ψ) = s.spinorH1Embedding ψ
  exact (s.spinorH1Positive_embedding ψ).trans
    (congrArg s.spinorH1Embedding (s.nativeSpinorPositive_inclusion φ))

/-- The actual smooth chiral bundle sections are dense in the original completed sector. -/
theorem denseRange_positiveSpinorH1Embedding :
    DenseRange s.positiveSpinorH1Embedding := by
  apply s.denseRange_spinorH1PositiveProjection_embedding.mono
  rintro _ ⟨ψ, rfl⟩
  refine ⟨s.nativePositiveSpinorProjection (s.toH1SpinorSection ψ), ?_⟩
  apply Subtype.ext
  rw [s.positiveSpinorH1Embedding_apply, s.spinorH1PositiveProjection_apply,
    s.spinorH1Positive_embedding]
  rfl

/-- The original smooth negative bundle sections embed in the actual H1 chiral sector. -/
@[expose] def negativeSpinorH1Embedding :
    ContMDiffSection I E(-1) ∞ (s.chiralSpinorCore (-1)).Fiber →ₗ[ℂ]
      s.spinorH1NegativeSubspace :=
  s.spinorH1NegativeProjection.toLinearMap.comp
    (s.spinorH1Embedding.toLinearMap.comp s.nativeNegativeSpinorInclusion)

/-- This embedding uses the exact original full native inclusion and original completion. -/
theorem negativeSpinorH1Embedding_apply
    (φ : ContMDiffSection I E(-1) ∞ (s.chiralSpinorCore (-1)).Fiber) :
    (s.negativeSpinorH1Embedding φ : s.SpinorH1) =
      s.spinorH1Embedding (s.nativeNegativeSpinorInclusion φ) := by
  let ψ : s.SmoothSpinorH1 := s.nativeNegativeSpinorInclusion φ
  change s.spinorH1Negative (s.spinorH1Embedding ψ) = s.spinorH1Embedding ψ
  exact (s.spinorH1Negative_embedding ψ).trans
    (congrArg s.spinorH1Embedding (s.nativeSpinorNegative_inclusion φ))

/-- The actual smooth chiral bundle sections are dense in the original completed sector. -/
theorem denseRange_negativeSpinorH1Embedding :
    DenseRange s.negativeSpinorH1Embedding := by
  apply s.denseRange_spinorH1NegativeProjection_embedding.mono
  rintro _ ⟨ψ, rfl⟩
  refine ⟨s.nativeNegativeSpinorProjection (s.toH1SpinorSection ψ), ?_⟩
  apply Subtype.ext
  rw [s.negativeSpinorH1Embedding_apply, s.spinorH1NegativeProjection_apply,
    s.spinorH1Negative_embedding]
  rfl

end Smoothability.TangentSpinLift
