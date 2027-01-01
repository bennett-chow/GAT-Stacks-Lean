import Continuation.SpinCCompatibility.L2Compatibility
import Continuation.SpinCCompatibility.NativeSmoothDirac
import Smoothability.Topology.TangentChiralNativeAgreement

/-! # Actual completed codomain compatibility

These equations use the accepted H1 domain and the actual donor L2 codomain.
They do not yet identify the donor finite-cutoff graph H1 domain.
-/

noncomputable section
open Bundle Filter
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

local instance CompletedNativeCompatibility_local_1
    (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance CompletedNativeCompatibility_local_2
    (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance CompletedNativeCompatibility_local_3
    : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance CompletedNativeCompatibility_local_4
    : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance CompletedNativeCompatibility_local_5
    : VectorBundle ℂ S s.spinorCore.Fiber := s.spinorSmoothAtlas_vectorBundle
local instance CompletedNativeCompatibility_local_6
    : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance CompletedNativeCompatibility_local_7
    (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold TangentSpinLift.spinorConnectionChart
  infer_instance
local instance CompletedNativeCompatibility_local_8
    (r : ℂ) (x : M) : IsTopologicalAddGroup ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup E(r))
local instance CompletedNativeCompatibility_local_9
    (r : ℂ) (x : M) : ContinuousSMul ℝ ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ E(r))
local instance CompletedNativeCompatibility_local_10
    (r : ℂ) : FiberBundle E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas r
local instance CompletedNativeCompatibility_local_11
    (r : ℂ) : VectorBundle ℝ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_realVectorBundle r
local instance CompletedNativeCompatibility_local_12
    (r : ℂ) : VectorBundle ℂ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_vectorBundle r
local instance CompletedNativeCompatibility_local_13
    : ContMDiffVectorBundle ∞ E(1) (s.chiralSpinorCore 1).Fiber I :=
  s.positiveSpinorSmoothAtlas_contMDiffVectorBundle
local instance CompletedNativeCompatibility_local_14
    : ContMDiffVectorBundle ∞ E(-1) (s.chiralSpinorCore (-1)).Fiber I :=
  s.negativeSpinorSmoothAtlas_contMDiffVectorBundle
local instance CompletedNativeCompatibility_local_15
    (r : ℂ) (a : M) : MemTrivializationAtlas (originalChiralChart s r a) := by
  unfold originalChiralChart
  infer_instance


variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- The accepted completed operator gives the literal donor native output on smooth input. -/
theorem positiveCompletedDirac_native_embedding
    (ψ : ContMDiffSection I E(1) ∞ (s.chiralSpinorCore 1).Fiber) :
    negativeL2Equiv s (s.positiveSpinorH1Dirac (s.positiveSpinorH1Embedding ψ)) =
      Spin4.negativeSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric
        ⟨Spin4.bundleDiracPlus (spinCConnectionForms s.smoothFrameLiftCover) s.metric
          (metricCoframe s.smoothFrameLiftCover) (positiveSmoothSectionEquiv s ψ),
          contMDiff_nativeDiracPlus s (positiveSmoothSectionEquiv s ψ)⟩ := by
  rw [s.positiveSpinorH1Dirac_embedding, negativeL2Equiv_embedding]
  apply congrArg (Spin4.negativeSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric)
  apply ContMDiffSection.ext
  intro x
  exact (nativeDiracPlus_intertwines s ψ x
    ((ψ.contMDiff x).mdifferentiableAt (by simp))).symm

/-- The actual source domain inclusion commutes with the L2 bundle isometry on smooth inputs. -/
theorem positiveCompletedInclusion_native_embedding
    (ψ : ContMDiffSection I E(1) ∞ (s.chiralSpinorCore 1).Fiber) :
    positiveL2Equiv s (s.positiveSpinorH1ToL2 (s.positiveSpinorH1Embedding ψ)) =
      Spin4.positiveSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric
        (positiveSmoothSectionEquiv s ψ) := by
  rw [s.positiveSpinorH1ToL2_embedding, positiveL2Equiv_embedding]

/-- The accepted completed operator gives the literal donor native output on smooth input. -/
theorem negativeCompletedDirac_native_embedding
    (ψ : ContMDiffSection I E((-1)) ∞ (s.chiralSpinorCore (-1)).Fiber) :
    positiveL2Equiv s (s.negativeSpinorH1Dirac (s.negativeSpinorH1Embedding ψ)) =
      Spin4.positiveSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric
        ⟨Spin4.bundleDiracMinus (spinCConnectionForms s.smoothFrameLiftCover) s.metric
          (metricCoframe s.smoothFrameLiftCover) (negativeSmoothSectionEquiv s ψ),
          contMDiff_nativeDiracMinus s (negativeSmoothSectionEquiv s ψ)⟩ := by
  rw [s.negativeSpinorH1Dirac_embedding, positiveL2Equiv_embedding]
  apply congrArg (Spin4.positiveSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric)
  apply ContMDiffSection.ext
  intro x
  exact (nativeDiracMinus_intertwines s ψ x
    ((ψ.contMDiff x).mdifferentiableAt (by simp))).symm

/-- The actual source domain inclusion commutes with the L2 bundle isometry on smooth inputs. -/
theorem negativeCompletedInclusion_native_embedding
    (ψ : ContMDiffSection I E((-1)) ∞ (s.chiralSpinorCore (-1)).Fiber) :
    negativeL2Equiv s (s.negativeSpinorH1ToL2 (s.negativeSpinorH1Embedding ψ)) =
      Spin4.negativeSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric
        (negativeSmoothSectionEquiv s ψ) := by
  rw [s.negativeSpinorH1ToL2_embedding, negativeL2Equiv_embedding]

end Smoothability.SpinSpinCCompatibility
