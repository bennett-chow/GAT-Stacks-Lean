import Continuation.SpinCCompatibility.NativeDiracCompatibility

/-! Independent consumers of the native intertwining API. -/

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

local instance NativeConsumer_local_1
    (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance NativeConsumer_local_2
    (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance NativeConsumer_local_3
    : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance NativeConsumer_local_4
    : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance NativeConsumer_local_5
    : VectorBundle ℂ S s.spinorCore.Fiber := s.spinorSmoothAtlas_vectorBundle
local instance NativeConsumer_local_6
    : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance NativeConsumer_local_7
    (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold TangentSpinLift.spinorConnectionChart
  infer_instance
local instance NativeConsumer_local_8
    (r : ℂ) (x : M) : IsTopologicalAddGroup ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup E(r))
local instance NativeConsumer_local_9
    (r : ℂ) (x : M) : ContinuousSMul ℝ ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ E(r))
local instance NativeConsumer_local_10
    (r : ℂ) : FiberBundle E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas r
local instance NativeConsumer_local_11
    (r : ℂ) : VectorBundle ℝ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_realVectorBundle r
local instance NativeConsumer_local_12
    (r : ℂ) : VectorBundle ℂ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_vectorBundle r
local instance NativeConsumer_local_13
    : ContMDiffVectorBundle ∞ E(1) (s.chiralSpinorCore 1).Fiber I :=
  s.positiveSpinorSmoothAtlas_contMDiffVectorBundle
local instance NativeConsumer_local_14
    : ContMDiffVectorBundle ∞ E(-1) (s.chiralSpinorCore (-1)).Fiber I :=
  s.negativeSpinorSmoothAtlas_contMDiffVectorBundle
local instance NativeConsumer_local_15
    (r : ℂ) (a : M) : MemTrivializationAtlas (originalChiralChart s r a) := by
  unfold originalChiralChart
  infer_instance



/-- A native zero-mode is transported in both directions, on the actual original fiber. -/
theorem nativePlus_kernel_iff (ψ : ∀ y, (s.chiralSpinorCore 1).Fiber y)
    (x : M) (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, E(1)))
      (fun y => TotalSpace.mk' E(1) y (ψ y)) x) :
    Spin4.bundleDiracPlus (spinCConnectionForms s.smoothFrameLiftCover) s.metric
      (metricCoframe s.smoothFrameLiftCover) (fun y => positiveFiberEquiv s y (ψ y)) x = 0 ↔
      s.positiveSpinorDirac ψ x = 0 := by
  rw [nativeDiracPlus_intertwines s ψ x hψ]
  exact map_eq_zero_iff (negativeFiberEquiv s x) (negativeFiberEquiv s x).injective

/-- A native zero-mode is transported in both directions, on the actual original fiber. -/
theorem nativeMinus_kernel_iff (ψ : ∀ y, (s.chiralSpinorCore (-1)).Fiber y)
    (x : M) (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, E((-1))))
      (fun y => TotalSpace.mk' E((-1)) y (ψ y)) x) :
    Spin4.bundleDiracMinus (spinCConnectionForms s.smoothFrameLiftCover) s.metric
      (metricCoframe s.smoothFrameLiftCover) (fun y => negativeFiberEquiv s y (ψ y)) x = 0 ↔
      s.negativeSpinorDirac ψ x = 0 := by
  rw [nativeDiracMinus_intertwines s ψ x hψ]
  exact map_eq_zero_iff (positiveFiberEquiv s x) (positiveFiberEquiv s x).injective

end Smoothability.SpinSpinCCompatibility
