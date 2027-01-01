import Continuation.SpinCCompatibility.L2Compatibility
import Continuation.SpinCCompatibility.Donor.ConnectionEnergyNorm4

/-! # Exact intrinsic H1 energy comparison on the actual smooth carriers -/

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

local instance H1EnergyCompatibility_local_1
    (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance H1EnergyCompatibility_local_2
    (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance H1EnergyCompatibility_local_3
    : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance H1EnergyCompatibility_local_4
    : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance H1EnergyCompatibility_local_5
    : VectorBundle ℂ S s.spinorCore.Fiber := s.spinorSmoothAtlas_vectorBundle
local instance H1EnergyCompatibility_local_6
    : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance H1EnergyCompatibility_local_7
    (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold TangentSpinLift.spinorConnectionChart
  infer_instance
local instance H1EnergyCompatibility_local_8
    (r : ℂ) (x : M) : IsTopologicalAddGroup ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup E(r))
local instance H1EnergyCompatibility_local_9
    (r : ℂ) (x : M) : ContinuousSMul ℝ ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ E(r))
local instance H1EnergyCompatibility_local_10
    (r : ℂ) : FiberBundle E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas r
local instance H1EnergyCompatibility_local_11
    (r : ℂ) : VectorBundle ℝ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_realVectorBundle r
local instance H1EnergyCompatibility_local_12
    (r : ℂ) : VectorBundle ℂ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_vectorBundle r
local instance H1EnergyCompatibility_local_13
    : ContMDiffVectorBundle ∞ E(1) (s.chiralSpinorCore 1).Fiber I :=
  s.positiveSpinorSmoothAtlas_contMDiffVectorBundle
local instance H1EnergyCompatibility_local_14
    : ContMDiffVectorBundle ∞ E(-1) (s.chiralSpinorCore (-1)).Fiber I :=
  s.negativeSpinorSmoothAtlas_contMDiffVectorBundle
local instance H1EnergyCompatibility_local_15
    (r : ℂ) (a : M) : MemTrivializationAtlas (originalChiralChart s r a) := by
  unfold originalChiralChart
  infer_instance


variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

open Spin4.ConnectionH1Comparison4

/-- The actual source H1 norm is exactly the donor L2 norm plus its native connection energy. -/
theorem positiveH1Embedding_norm_sq
    (ψ : ContMDiffSection I E(1) ∞ (s.chiralSpinorCore 1).Fiber) :
    ‖s.positiveSpinorH1Embedding ψ‖ ^ 2 =
      ‖Spin4.positiveSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric
        (positiveSmoothL2Equiv s ψ)‖ ^ 2 +
      connectionEnergyNorm (spinCConnectionForms s.smoothFrameLiftCover).positiveCovariantDerivative
        s.metric (positiveSmoothSectionEquiv s ψ) ^ 2 := by
  borelize M
  let Ψ : s.SmoothSpinorH1 := s.nativePositiveSpinorInclusion ψ
  have hnorm : ‖s.positiveSpinorH1Embedding ψ‖ = ‖Ψ‖ := by
    change ‖(s.positiveSpinorH1Embedding ψ : s.SpinorH1)‖ = _
    rw [s.positiveSpinorH1Embedding_apply]
    exact s.spinorH1Embedding.norm_map Ψ
  have hl2 : ‖Spin4.positiveSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric
      (positiveSmoothL2Equiv s ψ)‖ = ‖s.smoothSpinorH1ToL2 Ψ‖ := by
    refine (positiveL2Embedding_norm s ψ).trans ?_
    change ‖(s.positiveSpinorL2Embedding ψ : s.SpinorL2)‖ = _
    rw [s.positiveSpinorL2Embedding_apply]
    exact s.spinorL2Embedding.norm_map (s.smoothSpinorH1ToL2 Ψ)
  rw [hnorm, s.norm_smoothSpinorH1_sq, hl2, connectionEnergyNorm_sq]
  congr 1
  have hμ : s.metricVolume =
      DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M s.metric :=
    (donorVolume_eq_accepted s.metric).symm
  rw [hμ]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  exact congrArg Complex.re (positiveConnection_energy s ψ ψ x
    ((ψ.contMDiff x).mdifferentiableAt (by simp))
    ((ψ.contMDiff x).mdifferentiableAt (by simp))).symm

/-- Both actual donor energy components control the source intrinsic H1 norm. -/
theorem positiveH1Embedding_le_L2_add_energy
    (ψ : ContMDiffSection I E(1) ∞ (s.chiralSpinorCore 1).Fiber) :
    ‖s.positiveSpinorH1Embedding ψ‖ ≤
      ‖Spin4.positiveSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric
        (positiveSmoothL2Equiv s ψ)‖ +
      connectionEnergyNorm (spinCConnectionForms s.smoothFrameLiftCover).positiveCovariantDerivative
        s.metric (positiveSmoothSectionEquiv s ψ) := by
  have h := positiveH1Embedding_norm_sq s ψ
  have he := connectionEnergyNorm_nonneg
    (spinCConnectionForms s.smoothFrameLiftCover).positiveCovariantDerivative
    s.metric (positiveSmoothSectionEquiv s ψ)
  nlinarith [norm_nonneg (s.positiveSpinorH1Embedding ψ),
    norm_nonneg (Spin4.positiveSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric
      (positiveSmoothL2Equiv s ψ)),
    mul_nonneg (norm_nonneg (Spin4.positiveSmoothEmbedding
      (spinCCocycle s.smoothFrameLiftCover) s.metric (positiveSmoothL2Equiv s ψ))) he]

/-- The sum of the actual donor L2 and energy norms is uniformly bounded by twice H1. -/
theorem positiveL2_add_energy_le_H1
    (ψ : ContMDiffSection I E(1) ∞ (s.chiralSpinorCore 1).Fiber) :
    ‖Spin4.positiveSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric
        (positiveSmoothL2Equiv s ψ)‖ +
      connectionEnergyNorm (spinCConnectionForms s.smoothFrameLiftCover).positiveCovariantDerivative
        s.metric (positiveSmoothSectionEquiv s ψ) ≤ 2 * ‖s.positiveSpinorH1Embedding ψ‖ := by
  have h := positiveH1Embedding_norm_sq s ψ
  have he := connectionEnergyNorm_nonneg
    (spinCConnectionForms s.smoothFrameLiftCover).positiveCovariantDerivative
    s.metric (positiveSmoothSectionEquiv s ψ)
  have hn := norm_nonneg (s.positiveSpinorH1Embedding ψ)
  have hl := norm_nonneg (Spin4.positiveSmoothEmbedding
    (spinCCocycle s.smoothFrameLiftCover) s.metric (positiveSmoothL2Equiv s ψ))
  have hs := sq_nonneg (‖Spin4.positiveSmoothEmbedding
    (spinCCocycle s.smoothFrameLiftCover) s.metric (positiveSmoothL2Equiv s ψ)‖ -
      connectionEnergyNorm (spinCConnectionForms s.smoothFrameLiftCover).positiveCovariantDerivative
        s.metric (positiveSmoothSectionEquiv s ψ))
  nlinarith

/-- The actual source H1 norm is exactly the donor L2 norm plus its native connection energy. -/
theorem negativeH1Embedding_norm_sq
    (ψ : ContMDiffSection I E((-1)) ∞ (s.chiralSpinorCore (-1)).Fiber) :
    ‖s.negativeSpinorH1Embedding ψ‖ ^ 2 =
      ‖Spin4.negativeSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric
        (negativeSmoothL2Equiv s ψ)‖ ^ 2 +
      connectionEnergyNorm (spinCConnectionForms s.smoothFrameLiftCover).negativeCovariantDerivative
        s.metric (negativeSmoothSectionEquiv s ψ) ^ 2 := by
  borelize M
  let Ψ : s.SmoothSpinorH1 := s.nativeNegativeSpinorInclusion ψ
  have hnorm : ‖s.negativeSpinorH1Embedding ψ‖ = ‖Ψ‖ := by
    change ‖(s.negativeSpinorH1Embedding ψ : s.SpinorH1)‖ = _
    rw [s.negativeSpinorH1Embedding_apply]
    exact s.spinorH1Embedding.norm_map Ψ
  have hl2 : ‖Spin4.negativeSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric
      (negativeSmoothL2Equiv s ψ)‖ = ‖s.smoothSpinorH1ToL2 Ψ‖ := by
    refine (negativeL2Embedding_norm s ψ).trans ?_
    change ‖(s.negativeSpinorL2Embedding ψ : s.SpinorL2)‖ = _
    rw [s.negativeSpinorL2Embedding_apply]
    exact s.spinorL2Embedding.norm_map (s.smoothSpinorH1ToL2 Ψ)
  rw [hnorm, s.norm_smoothSpinorH1_sq, hl2, connectionEnergyNorm_sq]
  congr 1
  have hμ : s.metricVolume =
      DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M s.metric :=
    (donorVolume_eq_accepted s.metric).symm
  rw [hμ]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  exact congrArg Complex.re (negativeConnection_energy s ψ ψ x
    ((ψ.contMDiff x).mdifferentiableAt (by simp))
    ((ψ.contMDiff x).mdifferentiableAt (by simp))).symm

/-- Both actual donor energy components control the source intrinsic H1 norm. -/
theorem negativeH1Embedding_le_L2_add_energy
    (ψ : ContMDiffSection I E((-1)) ∞ (s.chiralSpinorCore (-1)).Fiber) :
    ‖s.negativeSpinorH1Embedding ψ‖ ≤
      ‖Spin4.negativeSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric
        (negativeSmoothL2Equiv s ψ)‖ +
      connectionEnergyNorm (spinCConnectionForms s.smoothFrameLiftCover).negativeCovariantDerivative
        s.metric (negativeSmoothSectionEquiv s ψ) := by
  have h := negativeH1Embedding_norm_sq s ψ
  have he := connectionEnergyNorm_nonneg
    (spinCConnectionForms s.smoothFrameLiftCover).negativeCovariantDerivative
    s.metric (negativeSmoothSectionEquiv s ψ)
  nlinarith [norm_nonneg (s.negativeSpinorH1Embedding ψ),
    norm_nonneg (Spin4.negativeSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric
      (negativeSmoothL2Equiv s ψ)),
    mul_nonneg (norm_nonneg (Spin4.negativeSmoothEmbedding
      (spinCCocycle s.smoothFrameLiftCover) s.metric (negativeSmoothL2Equiv s ψ))) he]

/-- The sum of the actual donor L2 and energy norms is uniformly bounded by twice H1. -/
theorem negativeL2_add_energy_le_H1
    (ψ : ContMDiffSection I E((-1)) ∞ (s.chiralSpinorCore (-1)).Fiber) :
    ‖Spin4.negativeSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric
        (negativeSmoothL2Equiv s ψ)‖ +
      connectionEnergyNorm (spinCConnectionForms s.smoothFrameLiftCover).negativeCovariantDerivative
        s.metric (negativeSmoothSectionEquiv s ψ) ≤ 2 * ‖s.negativeSpinorH1Embedding ψ‖ := by
  have h := negativeH1Embedding_norm_sq s ψ
  have he := connectionEnergyNorm_nonneg
    (spinCConnectionForms s.smoothFrameLiftCover).negativeCovariantDerivative
    s.metric (negativeSmoothSectionEquiv s ψ)
  have hn := norm_nonneg (s.negativeSpinorH1Embedding ψ)
  have hl := norm_nonneg (Spin4.negativeSmoothEmbedding
    (spinCCocycle s.smoothFrameLiftCover) s.metric (negativeSmoothL2Equiv s ψ))
  have hs := sq_nonneg (‖Spin4.negativeSmoothEmbedding
    (spinCCocycle s.smoothFrameLiftCover) s.metric (negativeSmoothL2Equiv s ψ)‖ -
      connectionEnergyNorm (spinCConnectionForms s.smoothFrameLiftCover).negativeCovariantDerivative
        s.metric (negativeSmoothSectionEquiv s ψ))
  nlinarith

end Smoothability.SpinSpinCCompatibility
