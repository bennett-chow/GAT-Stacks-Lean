import Continuation.DiracNativeCurvature.NativePreservation

/-! The actual chiral Dirac squares with the literal raw trace and original curvature. -/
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
  [T2Space M] [I.Boundaryless] (s : TangentSpinLift I M)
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

/-- The actual positive chiral square has the literal raw principal part and original potential. -/
theorem nativeDiracSquarePlus_eq_neg_raw_add_curvature (ψ : ∀ y, V₊ y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, Spin4.positiveSpinors)) ∞
      (fun y => TotalSpace.mk' Spin4.positiveSpinors y (ψ y))) (x : M) :
    (D₋) ((D₊) ψ) x = -rawBundleConnLap s.metric (Aₛ).positiveCovariantDerivative ψ x +
      positiveNativeCurvatureEndomorphism s x (ψ x) := by
  have h := originalDiracSquare_eq_neg_raw_add_curvature s _
    ((contMDiff_positiveNativeSpinorInclusion s).comp hψ) x
  rw [nativeDiracSquarePlus_inclusion s ψ hψ,
    positiveNativeRawConnectionLaplacian_inclusion s ψ hψ] at h
  have hp := congrArg (positiveNativeSpinorProjection s x) h
  simpa only [map_add, map_neg, positiveNativeSpinorProjection_inclusion,
    positiveNativeCurvatureEndomorphism_apply] using hp

/-- The original raw-minus-curvature Laplacian has the negative native Dirac-square sign. -/
theorem positiveNativeConnectionLaplace_eq_neg_diracSquare (ψ : ∀ y, V₊ y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, Spin4.positiveSpinors)) ∞
      (fun y => TotalSpace.mk' Spin4.positiveSpinors y (ψ y))) (x : M) :
    rawBundleConnLap s.metric (Aₛ).positiveCovariantDerivative ψ x -
        positiveNativeCurvatureEndomorphism s x (ψ x) = -(D₋) ((D₊) ψ) x := by
  rw [nativeDiracSquarePlus_eq_neg_raw_add_curvature s ψ hψ]
  abel

/-- The actual raw-minus-curvature expression sends genuine smooth sections to smooth sections. -/
theorem contMDiff_positiveNativeConnectionLaplace (ψ : ∀ y, V₊ y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, Spin4.positiveSpinors)) ∞
      (fun y => TotalSpace.mk' Spin4.positiveSpinors y (ψ y))) :
    ContMDiff I (I.prod 𝓘(ℝ, Spin4.positiveSpinors)) ∞
      (fun y => TotalSpace.mk' Spin4.positiveSpinors y
        (rawBundleConnLap s.metric (Aₛ).positiveCovariantDerivative ψ y -
          positiveNativeCurvatureEndomorphism s y (ψ y))) :=
  (contMDiff_positiveNativeRawConnectionLaplacian s ψ hψ).sub_section
    ((contMDiff_positiveNativeCurvatureEndomorphism s).clm_bundle_apply hψ)

/-- The actual negative chiral square has the literal raw principal part and original potential. -/
theorem nativeDiracSquareMinus_eq_neg_raw_add_curvature (ψ : ∀ y, V₋ y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, Spin4.negativeSpinors)) ∞
      (fun y => TotalSpace.mk' Spin4.negativeSpinors y (ψ y))) (x : M) :
    (D₊) ((D₋) ψ) x = -rawBundleConnLap s.metric (Aₛ).negativeCovariantDerivative ψ x +
      negativeNativeCurvatureEndomorphism s x (ψ x) := by
  have h := originalDiracSquare_eq_neg_raw_add_curvature s _
    ((contMDiff_negativeNativeSpinorInclusion s).comp hψ) x
  rw [nativeDiracSquareMinus_inclusion s ψ hψ,
    negativeNativeRawConnectionLaplacian_inclusion s ψ hψ] at h
  have hp := congrArg (negativeNativeSpinorProjection s x) h
  simpa only [map_add, map_neg, negativeNativeSpinorProjection_inclusion,
    negativeNativeCurvatureEndomorphism_apply] using hp

/-- The original raw-minus-curvature Laplacian has the negative native Dirac-square sign. -/
theorem negativeNativeConnectionLaplace_eq_neg_diracSquare (ψ : ∀ y, V₋ y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, Spin4.negativeSpinors)) ∞
      (fun y => TotalSpace.mk' Spin4.negativeSpinors y (ψ y))) (x : M) :
    rawBundleConnLap s.metric (Aₛ).negativeCovariantDerivative ψ x -
        negativeNativeCurvatureEndomorphism s x (ψ x) = -(D₊) ((D₋) ψ) x := by
  rw [nativeDiracSquareMinus_eq_neg_raw_add_curvature s ψ hψ]
  abel

/-- The actual raw-minus-curvature expression sends genuine smooth sections to smooth sections. -/
theorem contMDiff_negativeNativeConnectionLaplace (ψ : ∀ y, V₋ y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, Spin4.negativeSpinors)) ∞
      (fun y => TotalSpace.mk' Spin4.negativeSpinors y (ψ y))) :
    ContMDiff I (I.prod 𝓘(ℝ, Spin4.negativeSpinors)) ∞
      (fun y => TotalSpace.mk' Spin4.negativeSpinors y
        (rawBundleConnLap s.metric (Aₛ).negativeCovariantDerivative ψ y -
          negativeNativeCurvatureEndomorphism s y (ψ y))) :=
  (contMDiff_negativeNativeRawConnectionLaplacian s ψ hψ).sub_section
    ((contMDiff_negativeNativeCurvatureEndomorphism s).clm_bundle_apply hψ)

end Smoothability.SpinSpinCCompatibility
