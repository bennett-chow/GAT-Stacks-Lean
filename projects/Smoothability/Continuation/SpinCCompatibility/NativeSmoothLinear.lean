import Continuation.SpinCCompatibility.CompletedNativeCompatibility

/-! # Complex linearity of the literal native smooth Dirac operators -/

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

local instance NativeSmoothLinear_local_1
    (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance NativeSmoothLinear_local_2
    (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance NativeSmoothLinear_local_3
    : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance NativeSmoothLinear_local_4
    : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance NativeSmoothLinear_local_5
    : VectorBundle ℂ S s.spinorCore.Fiber := s.spinorSmoothAtlas_vectorBundle
local instance NativeSmoothLinear_local_6
    : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance NativeSmoothLinear_local_7
    (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold TangentSpinLift.spinorConnectionChart
  infer_instance
local instance NativeSmoothLinear_local_8
    (r : ℂ) (x : M) : IsTopologicalAddGroup ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup E(r))
local instance NativeSmoothLinear_local_9
    (r : ℂ) (x : M) : ContinuousSMul ℝ ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ E(r))
local instance NativeSmoothLinear_local_10
    (r : ℂ) : FiberBundle E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas r
local instance NativeSmoothLinear_local_11
    (r : ℂ) : VectorBundle ℝ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_realVectorBundle r
local instance NativeSmoothLinear_local_12
    (r : ℂ) : VectorBundle ℂ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_vectorBundle r
local instance NativeSmoothLinear_local_13
    : ContMDiffVectorBundle ∞ E(1) (s.chiralSpinorCore 1).Fiber I :=
  s.positiveSpinorSmoothAtlas_contMDiffVectorBundle
local instance NativeSmoothLinear_local_14
    : ContMDiffVectorBundle ∞ E(-1) (s.chiralSpinorCore (-1)).Fiber I :=
  s.negativeSpinorSmoothAtlas_contMDiffVectorBundle
local instance NativeSmoothLinear_local_15
    (r : ℂ) (a : M) : MemTrivializationAtlas (originalChiralChart s r a) := by
  unfold originalChiralChart
  infer_instance


variable [CompactSpace M] [T2Space M]
private local instance nativeSmoothLinearBorel : MeasurableSpace M := borel M
private local instance nativeSmoothLinearBorelSpace : BorelSpace M := ⟨rfl⟩

/-- The literal donor native smooth Dirac function, bundled complex-linearly.
The value field is the native formula; comparison supplies only the linearity proof. -/
def positiveNativeSmoothDirac :
    Spin4.PositiveSmoothL2 (spinCCocycle s.smoothFrameLiftCover) s.metric →ₗ[ℂ]
      Spin4.NegativeSmoothL2 (spinCCocycle s.smoothFrameLiftCover) s.metric :=
  let T := (negativeSmoothL2Equiv s).toLinearMap.comp
    ((positiveOriginalSmoothDirac s).comp (positiveSmoothL2Equiv s).symm.toLinearMap)
  T.copy (fun ψ => ⟨Spin4.bundleDiracPlus (spinCConnectionForms s.smoothFrameLiftCover)
    s.metric (metricCoframe s.smoothFrameLiftCover) (HermitianSectionL2.toSection I _ ψ),
    contMDiff_nativeDiracPlus s (HermitianSectionL2.toSection I _ ψ)⟩)
    (by
      funext ψ
      apply ContMDiffSection.ext
      intro x
      exact nativeDiracPlus_smooth_inverse s (HermitianSectionL2.toSection I _ ψ) x)

/-- The linear wrapper evaluates to the donor's original native operator. -/
theorem positiveNativeSmoothDirac_apply
    (ψ : Spin4.PositiveSmoothL2 (spinCCocycle s.smoothFrameLiftCover) s.metric) (x : M) :
    HermitianSectionL2.toSection I _ (positiveNativeSmoothDirac s ψ) x =
      Spin4.bundleDiracPlus (spinCConnectionForms s.smoothFrameLiftCover)
        s.metric (metricCoframe s.smoothFrameLiftCover)
        (HermitianSectionL2.toSection I _ ψ) x := rfl

/-- Smooth input compatibility in the actual completed codomain. -/
theorem positiveNativeSmoothDirac_embedding
    (ψ : ContMDiffSection I E(1) ∞ (s.chiralSpinorCore 1).Fiber) :
    Spin4.negativeSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric
      (positiveNativeSmoothDirac s (positiveSmoothL2Equiv s ψ)) =
        negativeL2Equiv s (s.positiveSpinorH1Dirac (s.positiveSpinorH1Embedding ψ)) := by
  rw [positiveCompletedDirac_native_embedding]
  rfl

/-- The literal donor native smooth Dirac function, bundled complex-linearly.
The value field is the native formula; comparison supplies only the linearity proof. -/
def negativeNativeSmoothDirac :
    Spin4.NegativeSmoothL2 (spinCCocycle s.smoothFrameLiftCover) s.metric →ₗ[ℂ]
      Spin4.PositiveSmoothL2 (spinCCocycle s.smoothFrameLiftCover) s.metric :=
  let T := (positiveSmoothL2Equiv s).toLinearMap.comp
    ((negativeOriginalSmoothDirac s).comp (negativeSmoothL2Equiv s).symm.toLinearMap)
  T.copy (fun ψ => ⟨Spin4.bundleDiracMinus (spinCConnectionForms s.smoothFrameLiftCover)
    s.metric (metricCoframe s.smoothFrameLiftCover) (HermitianSectionL2.toSection I _ ψ),
    contMDiff_nativeDiracMinus s (HermitianSectionL2.toSection I _ ψ)⟩)
    (by
      funext ψ
      apply ContMDiffSection.ext
      intro x
      exact nativeDiracMinus_smooth_inverse s (HermitianSectionL2.toSection I _ ψ) x)

/-- The linear wrapper evaluates to the donor's original native operator. -/
theorem negativeNativeSmoothDirac_apply
    (ψ : Spin4.NegativeSmoothL2 (spinCCocycle s.smoothFrameLiftCover) s.metric) (x : M) :
    HermitianSectionL2.toSection I _ (negativeNativeSmoothDirac s ψ) x =
      Spin4.bundleDiracMinus (spinCConnectionForms s.smoothFrameLiftCover)
        s.metric (metricCoframe s.smoothFrameLiftCover)
        (HermitianSectionL2.toSection I _ ψ) x := rfl

/-- Smooth input compatibility in the actual completed codomain. -/
theorem negativeNativeSmoothDirac_embedding
    (ψ : ContMDiffSection I E((-1)) ∞ (s.chiralSpinorCore (-1)).Fiber) :
    Spin4.positiveSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric
      (negativeNativeSmoothDirac s (negativeSmoothL2Equiv s ψ)) =
        positiveL2Equiv s (s.negativeSpinorH1Dirac (s.negativeSpinorH1Embedding ψ)) := by
  rw [negativeCompletedDirac_native_embedding]
  rfl

end Smoothability.SpinSpinCCompatibility
