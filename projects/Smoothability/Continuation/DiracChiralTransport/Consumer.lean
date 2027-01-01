import Continuation.DiracChiralTransport.All

/-! External consumers of the original native chiral transport. -/
noncomputable section
open Bundle Set IndexTheory.Index
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology Matrix
namespace Smoothability.SpinSpinCCompatibility
open PositiveCliffordQuaternionic
attribute [local instance] NativeChiralCompatibility_local_1 NativeChiralCompatibility_local_2
  NativeChiralCompatibility_local_3 NativeChiralCompatibility_local_4
  NativeChiralCompatibility_local_5 NativeChiralCompatibility_local_6
  NativeChiralCompatibility_local_7 NativeChiralCompatibility_local_8
  NativeChiralCompatibility_local_9 NativeChiralCompatibility_local_10
  NativeChiralCompatibility_local_11 NativeChiralCompatibility_local_12
  NativeChiralCompatibility_local_13 NativeChiralCompatibility_local_14
  NativeChiralCompatibility_local_15
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ
local notation "E₊" => Module.End.eigenspace (Matrix.toLin' chirality) (1 : ℂ)
local notation "E₋" => Module.End.eigenspace (Matrix.toLin' chirality) (-1 : ℂ)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] (s : TangentSpinLift I M)
local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)

local notation "Aₛ" => spinCConnectionForms s.smoothFrameLiftCover

private local instance positiveFiberAdd (x : M) : IsTopologicalAddGroup (V₊ x) :=
  inferInstanceAs (IsTopologicalAddGroup Spin4.positiveSpinors)
private local instance negativeFiberAdd (x : M) : IsTopologicalAddGroup (V₋ x) :=
  inferInstanceAs (IsTopologicalAddGroup Spin4.negativeSpinors)
private local instance positiveFiberSMul (x : M) : ContinuousSMul ℝ (V₊ x) :=
  inferInstanceAs (ContinuousSMul ℝ Spin4.positiveSpinors)
private local instance negativeFiberSMul (x : M) : ContinuousSMul ℝ (V₋ x) :=
  inferInstanceAs (ContinuousSMul ℝ Spin4.negativeSpinors)
local notation "D₊" => Spin4.bundleDiracPlus (Aₛ) s.metric
  (metricCoframe s.smoothFrameLiftCover)
local notation "D₋" => Spin4.bundleDiracMinus (Aₛ) s.metric
  (metricCoframe s.smoothFrameLiftCover)

-- An arbitrary original smooth native section has smooth second raw iterate.
example (ψ : ContMDiffSection I Spin4.positiveSpinors ∞ V₊) :
    ContMDiff I (I.prod 𝓘(ℝ, Spin4.positiveSpinors)) ∞
      (fun y => TotalSpace.mk' Spin4.positiveSpinors y
        (rawBundleConnLap s.metric (Aₛ).positiveCovariantDerivative
          (rawBundleConnLap s.metric (Aₛ).positiveCovariantDerivative ψ) y)) :=
  contMDiff_positiveNativeRawConnectionLaplacian s _
    (contMDiff_positiveNativeRawConnectionLaplacian s ψ ψ.contMDiff)

-- Both actual second-order terms cancel to the independently defined original curvature.
example (ψ : ContMDiffSection I Spin4.positiveSpinors ∞ V₊) (x : M) :
    positiveNativeSpinorInclusion s x
      ((D₋) ((D₊) ψ) x + rawBundleConnLap s.metric (Aₛ).positiveCovariantDerivative ψ x) =
      s.spinCurvatureEndomorphism x (positiveNativeSpinorInclusion s x (ψ x)) := by
  have h := originalDiracSquare_eq_neg_raw_add_curvature s _
    ((contMDiff_positiveNativeSpinorInclusion s).comp ψ.contMDiff) x
  rw [nativeDiracSquarePlus_inclusion s ψ ψ.contMDiff,
    positiveNativeRawConnectionLaplacian_inclusion s ψ ψ.contMDiff] at h
  rw [map_add, h]
  abel

-- An arbitrary original smooth native section has smooth second raw iterate.
example (ψ : ContMDiffSection I Spin4.negativeSpinors ∞ V₋) :
    ContMDiff I (I.prod 𝓘(ℝ, Spin4.negativeSpinors)) ∞
      (fun y => TotalSpace.mk' Spin4.negativeSpinors y
        (rawBundleConnLap s.metric (Aₛ).negativeCovariantDerivative
          (rawBundleConnLap s.metric (Aₛ).negativeCovariantDerivative ψ) y)) :=
  contMDiff_negativeNativeRawConnectionLaplacian s _
    (contMDiff_negativeNativeRawConnectionLaplacian s ψ ψ.contMDiff)

-- Both actual second-order terms cancel to the independently defined original curvature.
example (ψ : ContMDiffSection I Spin4.negativeSpinors ∞ V₋) (x : M) :
    negativeNativeSpinorInclusion s x
      ((D₊) ((D₋) ψ) x + rawBundleConnLap s.metric (Aₛ).negativeCovariantDerivative ψ x) =
      s.spinCurvatureEndomorphism x (negativeNativeSpinorInclusion s x (ψ x)) := by
  have h := originalDiracSquare_eq_neg_raw_add_curvature s _
    ((contMDiff_negativeNativeSpinorInclusion s).comp ψ.contMDiff) x
  rw [nativeDiracSquareMinus_inclusion s ψ ψ.contMDiff,
    negativeNativeRawConnectionLaplacian_inclusion s ψ ψ.contMDiff] at h
  rw [map_add, h]
  abel

end Smoothability.SpinSpinCCompatibility
