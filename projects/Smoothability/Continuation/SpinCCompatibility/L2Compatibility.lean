import Continuation.SpinCCompatibility.SmoothSectionCompatibility
import Continuation.SpinCCompatibility.HermitianEnergyCompatibility
import Continuation.SpinCCompatibility.Donor.SpinorL2Space4
import Smoothability.Topology.TangentChiralNativeEmbedding
import Mathlib.Analysis.Normed.Operator.Extend
import Smoothability.Topology.ComplexNativeSection

/-! # Isometries between the actual chiral L2 completions -/

noncomputable section
open Bundle Filter MeasureTheory
open scoped Manifold ContDiff Matrix Topology
open IndexTheory.Index

namespace Smoothability.SpinSpinCCompatibility
open PositiveCliffordQuaternionic
open Spin4.BundleSquareTransport4.Helpers
local notation "S" => Fin 4 → ℂ
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

local instance L2Compatibility_local_1
    (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance L2Compatibility_local_2
    (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance L2Compatibility_local_3
    : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance L2Compatibility_local_4
    : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance L2Compatibility_local_5
    : VectorBundle ℂ S s.spinorCore.Fiber := s.spinorSmoothAtlas_vectorBundle
local instance L2Compatibility_local_6
    : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance L2Compatibility_local_7
    (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold TangentSpinLift.spinorConnectionChart
  infer_instance
local instance L2Compatibility_local_8
    (r : ℂ) (x : M) : IsTopologicalAddGroup ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup E(r))
local instance L2Compatibility_local_9
    (r : ℂ) (x : M) : ContinuousSMul ℝ ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ E(r))
local instance L2Compatibility_local_10
    (r : ℂ) : FiberBundle E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas r
local instance L2Compatibility_local_11
    (r : ℂ) : VectorBundle ℝ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_realVectorBundle r
local instance L2Compatibility_local_12
    (r : ℂ) : VectorBundle ℂ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_vectorBundle r
local instance L2Compatibility_local_13
    : ContMDiffVectorBundle ∞ E(1) (s.chiralSpinorCore 1).Fiber I :=
  s.positiveSpinorSmoothAtlas_contMDiffVectorBundle
local instance L2Compatibility_local_14
    : ContMDiffVectorBundle ∞ E(-1) (s.chiralSpinorCore (-1)).Fiber I :=
  s.negativeSpinorSmoothAtlas_contMDiffVectorBundle
local instance L2Compatibility_local_15
    (r : ℂ) (a : M) : MemTrivializationAtlas (originalChiralChart s r a) := by
  unfold originalChiralChart
  infer_instance


variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- The same smooth bundle map with the donor's explicit L2 norm tag. -/
def positiveSmoothL2Equiv :
    ContMDiffSection I E(1) ∞ (s.chiralSpinorCore 1).Fiber ≃ₗ[ℂ]
      Spin4.PositiveSmoothL2 (spinCCocycle s.smoothFrameLiftCover) s.metric :=
  positiveSmoothSectionEquiv s

/-- The same smooth bundle map with the donor's explicit L2 norm tag. -/
def negativeSmoothL2Equiv :
    ContMDiffSection I E((-1)) ∞ (s.chiralSpinorCore (-1)).Fiber ≃ₗ[ℂ]
      Spin4.NegativeSmoothL2 (spinCCocycle s.smoothFrameLiftCover) s.metric :=
  negativeSmoothSectionEquiv s

/-- The actual completed positive norm agrees on every original smooth section. -/
theorem positiveL2Embedding_norm
    (ψ : ContMDiffSection I E(1) ∞ (s.chiralSpinorCore 1).Fiber) :
    ‖Spin4.positiveSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric
      (positiveSmoothSectionEquiv s ψ)‖ = ‖s.positiveSpinorL2Embedding ψ‖ := by
  borelize M
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hnorm := HermitianSectionL2.norm_smoothEmbedding_sq I
    (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M s.metric)
    (positiveSmoothL2Equiv s ψ)
  change ‖Spin4.positiveSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric
    (positiveSmoothL2Equiv s ψ)‖ ^ 2 = _
  rw [show ‖Spin4.positiveSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric
    (positiveSmoothL2Equiv s ψ)‖ ^ 2 = _ from hnorm]
  change _ = ‖(s.positiveSpinorL2Embedding ψ : s.SpinorL2)‖ ^ 2
  rw [s.positiveSpinorL2Embedding_apply]
  have hsource := s.norm_spinorL2Embedding_sq
    (show s.SmoothSpinorL2 from s.nativePositiveSpinorInclusion ψ)
  rw [show ‖s.spinorL2Embedding (s.nativePositiveSpinorInclusion ψ)‖ ^ 2 = _ from hsource]
  have hμ : s.metricVolume =
      DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M s.metric :=
    (donorVolume_eq_accepted s.metric).symm
  rw [hμ]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change ‖positiveFiberEquiv s x (ψ x)‖ ^ 2 =
    (s.spinorHermitianFiber x (s.chiralSpinorInclusion 1 ⟨x, ψ x⟩).2
      (s.chiralSpinorInclusion 1 ⟨x, ψ x⟩).2).re
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact congrArg Complex.re (positiveFiberEquiv_hermitian s x (ψ x) (ψ x))

/-- Isometric equivalence of the original closed positive sector and the donor's actual L2. -/
def positiveL2Equiv : s.spinorL2PositiveSubspace ≃ₗᵢ[ℂ]
    Spin4.PositiveL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric := by
  borelize M
  exact (positiveSmoothL2Equiv s).extendOfIsometry s.positiveSpinorL2Embedding
    (Spin4.positiveSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric).toLinearMap
    s.denseRange_positiveSpinorL2Embedding
    (Spin4.denseRange_positiveSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric)
    (positiveL2Embedding_norm s)

/-- The completion equivalence acts on actual smooth sections by the constructed fiber map. -/
theorem positiveL2Equiv_embedding
    (ψ : ContMDiffSection I E(1) ∞ (s.chiralSpinorCore 1).Fiber) :
    positiveL2Equiv s (s.positiveSpinorL2Embedding ψ) =
      Spin4.positiveSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric
        (positiveSmoothSectionEquiv s ψ) :=
  by
    borelize M
    exact LinearEquiv.extendOfIsometry_eq
      (positiveSmoothL2Equiv s) s.positiveSpinorL2Embedding
      (Spin4.positiveSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric).toLinearMap
      s.denseRange_positiveSpinorL2Embedding
      (Spin4.denseRange_positiveSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric)
      (positiveL2Embedding_norm s) ψ

/-- The inverse completion map also retains the original actual smooth section carrier. -/
theorem positiveL2Equiv_symm_embedding
    (ψ : Spin4.PositiveSmoothL2 (spinCCocycle s.smoothFrameLiftCover) s.metric) :
    (positiveL2Equiv s).symm
      (Spin4.positiveSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric ψ) =
      s.positiveSpinorL2Embedding ((positiveSmoothSectionEquiv s).symm ψ) :=
  by
    borelize M
    exact LinearEquiv.extendOfIsometry_symm_eq
      (positiveSmoothL2Equiv s) s.positiveSpinorL2Embedding
      (Spin4.positiveSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric).toLinearMap
      s.denseRange_positiveSpinorL2Embedding
      (Spin4.denseRange_positiveSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric)
      (positiveL2Embedding_norm s) ψ

/-- The actual completed negative norm agrees on every original smooth section. -/
theorem negativeL2Embedding_norm
    (ψ : ContMDiffSection I E((-1)) ∞ (s.chiralSpinorCore (-1)).Fiber) :
    ‖Spin4.negativeSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric
      (negativeSmoothSectionEquiv s ψ)‖ = ‖s.negativeSpinorL2Embedding ψ‖ := by
  borelize M
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hnorm := HermitianSectionL2.norm_smoothEmbedding_sq I
    (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M s.metric)
    (negativeSmoothL2Equiv s ψ)
  change ‖Spin4.negativeSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric
    (negativeSmoothL2Equiv s ψ)‖ ^ 2 = _
  rw [show ‖Spin4.negativeSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric
    (negativeSmoothL2Equiv s ψ)‖ ^ 2 = _ from hnorm]
  change _ = ‖(s.negativeSpinorL2Embedding ψ : s.SpinorL2)‖ ^ 2
  rw [s.negativeSpinorL2Embedding_apply]
  have hsource := s.norm_spinorL2Embedding_sq
    (show s.SmoothSpinorL2 from s.nativeNegativeSpinorInclusion ψ)
  rw [show ‖s.spinorL2Embedding (s.nativeNegativeSpinorInclusion ψ)‖ ^ 2 = _ from hsource]
  have hμ : s.metricVolume =
      DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M s.metric :=
    (donorVolume_eq_accepted s.metric).symm
  rw [hμ]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change ‖negativeFiberEquiv s x (ψ x)‖ ^ 2 =
    (s.spinorHermitianFiber x (s.chiralSpinorInclusion (-1) ⟨x, ψ x⟩).2
      (s.chiralSpinorInclusion (-1) ⟨x, ψ x⟩).2).re
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact congrArg Complex.re (negativeFiberEquiv_hermitian s x (ψ x) (ψ x))

/-- Isometric equivalence of the original closed negative sector and the donor's actual L2. -/
def negativeL2Equiv : s.spinorL2NegativeSubspace ≃ₗᵢ[ℂ]
    Spin4.NegativeL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric := by
  borelize M
  exact (negativeSmoothL2Equiv s).extendOfIsometry s.negativeSpinorL2Embedding
    (Spin4.negativeSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric).toLinearMap
    s.denseRange_negativeSpinorL2Embedding
    (Spin4.denseRange_negativeSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric)
    (negativeL2Embedding_norm s)

/-- The completion equivalence acts on actual smooth sections by the constructed fiber map. -/
theorem negativeL2Equiv_embedding
    (ψ : ContMDiffSection I E((-1)) ∞ (s.chiralSpinorCore (-1)).Fiber) :
    negativeL2Equiv s (s.negativeSpinorL2Embedding ψ) =
      Spin4.negativeSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric
        (negativeSmoothSectionEquiv s ψ) :=
  by
    borelize M
    exact LinearEquiv.extendOfIsometry_eq
      (negativeSmoothL2Equiv s) s.negativeSpinorL2Embedding
      (Spin4.negativeSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric).toLinearMap
      s.denseRange_negativeSpinorL2Embedding
      (Spin4.denseRange_negativeSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric)
      (negativeL2Embedding_norm s) ψ

/-- The inverse completion map also retains the original actual smooth section carrier. -/
theorem negativeL2Equiv_symm_embedding
    (ψ : Spin4.NegativeSmoothL2 (spinCCocycle s.smoothFrameLiftCover) s.metric) :
    (negativeL2Equiv s).symm
      (Spin4.negativeSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric ψ) =
      s.negativeSpinorL2Embedding ((negativeSmoothSectionEquiv s).symm ψ) :=
  by
    borelize M
    exact LinearEquiv.extendOfIsometry_symm_eq
      (negativeSmoothL2Equiv s) s.negativeSpinorL2Embedding
      (Spin4.negativeSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric).toLinearMap
      s.denseRange_negativeSpinorL2Embedding
      (Spin4.denseRange_negativeSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric)
      (negativeL2Embedding_norm s) ψ

end Smoothability.SpinSpinCCompatibility
