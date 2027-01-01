import Continuation.DiracChiralTransport.NativeConnection
import Continuation.DiracConnectionSmooth.ActualConnection
import Continuation.DiracRawConnection.OriginalSquare

/-! The literal raw connection Laplacians intertwine under the actual chiral inclusions. -/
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

private instance modelFinrankNeZero : NeZero (Module.finrank ℝ E4) := ⟨by simp⟩
private local instance positiveFiberAdd (x : M) : IsTopologicalAddGroup (V₊ x) :=
  inferInstanceAs (IsTopologicalAddGroup Spin4.positiveSpinors)
private local instance negativeFiberAdd (x : M) : IsTopologicalAddGroup (V₋ x) :=
  inferInstanceAs (IsTopologicalAddGroup Spin4.negativeSpinors)
private local instance positiveFiberSMul (x : M) : ContinuousSMul ℝ (V₊ x) :=
  inferInstanceAs (ContinuousSMul ℝ Spin4.positiveSpinors)
private local instance negativeFiberSMul (x : M) : ContinuousSMul ℝ (V₋ x) :=
  inferInstanceAs (ContinuousSMul ℝ Spin4.negativeSpinors)

/-- The original positive raw operator retains its connection and Levi-Civita correction. -/
theorem positiveNativeRawConnectionLaplacian_inclusion (ψ : ∀ y, V₊ y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, Spin4.positiveSpinors)) ∞
      (fun y => TotalSpace.mk' Spin4.positiveSpinors y (ψ y))) (x : M) :
    rawBundleConnLap s.metric s.spinConnection
      (fun y => positiveNativeSpinorInclusion s y (ψ y)) x =
      positiveNativeSpinorInclusion s x
        (rawBundleConnLap s.metric (Aₛ).positiveCovariantDerivative ψ x) := by
  rw [rawBundleConnLap_def, rawBundleConnLap_def, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  let X := smoothOrthoFrame s.metric x i
  let η := covApply (Aₛ).positiveCovariantDerivative X ψ
  have hη : ContMDiff I (I.prod 𝓘(ℝ, Spin4.positiveSpinors)) ∞
      (fun y => TotalSpace.mk' Spin4.positiveSpinors y (η y)) :=
    (contMDiff_positiveNativeConnection s hψ).clm_bundle_apply
      (smoothOrthoFrame_smooth s.metric x i)
  have hd : covApply s.spinConnection X
      (fun y => positiveNativeSpinorInclusion s y (ψ y)) =
        (fun y => positiveNativeSpinorInclusion s y (η y)) := by
    funext y
    exact positiveNativeConnection_inclusion s ψ y
      ((hψ y).mdifferentiableAt (by simp)) (X y)
  rw [map_sub]
  change s.spinConnection (covApply s.spinConnection X
      (fun y => positiveNativeSpinorInclusion s y (ψ y))) x (X x) -
    s.spinConnection (fun y => positiveNativeSpinorInclusion s y (ψ y)) x
      (LeviCivita s.metric X x (X x)) = _
  rw [hd]
  exact congrArg₂ (fun a b : s.spinorCore.Fiber x => a - b)
    (positiveNativeConnection_inclusion s η x ((hη x).mdifferentiableAt (by simp)) (X x))
    (positiveNativeConnection_inclusion s ψ x ((hψ x).mdifferentiableAt (by simp))
      (LeviCivita s.metric X x (X x)))

/-- The literal positive raw Laplacian preserves smooth sections of the original native bundle. -/
theorem contMDiff_positiveNativeRawConnectionLaplacian (ψ : ∀ y, V₊ y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, Spin4.positiveSpinors)) ∞
      (fun y => TotalSpace.mk' Spin4.positiveSpinors y (ψ y))) :
    ContMDiff I (I.prod 𝓘(ℝ, Spin4.positiveSpinors)) ∞
      (fun y => TotalSpace.mk' Spin4.positiveSpinors y
        (rawBundleConnLap s.metric (Aₛ).positiveCovariantDerivative ψ y)) := by
  have h := (contMDiff_positiveNativeSpinorProjection s).comp
    (contMDiff_originalRawConnectionLaplacian s _
      ((contMDiff_positiveNativeSpinorInclusion s).comp hψ))
  apply h.congr
  intro y
  apply congrArg (fun z : V₊ y => TotalSpace.mk' Spin4.positiveSpinors y z)
  change rawBundleConnLap s.metric (Aₛ).positiveCovariantDerivative ψ y =
    positiveNativeSpinorProjection s y (rawBundleConnLap s.metric s.spinConnection
      (fun z => positiveNativeSpinorInclusion s z (ψ z)) y)
  rw [positiveNativeRawConnectionLaplacian_inclusion s ψ hψ,
    positiveNativeSpinorProjection_inclusion]

/-- The original negative raw operator retains its connection and Levi-Civita correction. -/
theorem negativeNativeRawConnectionLaplacian_inclusion (ψ : ∀ y, V₋ y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, Spin4.negativeSpinors)) ∞
      (fun y => TotalSpace.mk' Spin4.negativeSpinors y (ψ y))) (x : M) :
    rawBundleConnLap s.metric s.spinConnection
      (fun y => negativeNativeSpinorInclusion s y (ψ y)) x =
      negativeNativeSpinorInclusion s x
        (rawBundleConnLap s.metric (Aₛ).negativeCovariantDerivative ψ x) := by
  rw [rawBundleConnLap_def, rawBundleConnLap_def, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  let X := smoothOrthoFrame s.metric x i
  let η := covApply (Aₛ).negativeCovariantDerivative X ψ
  have hη : ContMDiff I (I.prod 𝓘(ℝ, Spin4.negativeSpinors)) ∞
      (fun y => TotalSpace.mk' Spin4.negativeSpinors y (η y)) :=
    (contMDiff_negativeNativeConnection s hψ).clm_bundle_apply
      (smoothOrthoFrame_smooth s.metric x i)
  have hd : covApply s.spinConnection X
      (fun y => negativeNativeSpinorInclusion s y (ψ y)) =
        (fun y => negativeNativeSpinorInclusion s y (η y)) := by
    funext y
    exact negativeNativeConnection_inclusion s ψ y
      ((hψ y).mdifferentiableAt (by simp)) (X y)
  rw [map_sub]
  change s.spinConnection (covApply s.spinConnection X
      (fun y => negativeNativeSpinorInclusion s y (ψ y))) x (X x) -
    s.spinConnection (fun y => negativeNativeSpinorInclusion s y (ψ y)) x
      (LeviCivita s.metric X x (X x)) = _
  rw [hd]
  exact congrArg₂ (fun a b : s.spinorCore.Fiber x => a - b)
    (negativeNativeConnection_inclusion s η x ((hη x).mdifferentiableAt (by simp)) (X x))
    (negativeNativeConnection_inclusion s ψ x ((hψ x).mdifferentiableAt (by simp))
      (LeviCivita s.metric X x (X x)))

/-- The literal negative raw Laplacian preserves smooth sections of the original native bundle. -/
theorem contMDiff_negativeNativeRawConnectionLaplacian (ψ : ∀ y, V₋ y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, Spin4.negativeSpinors)) ∞
      (fun y => TotalSpace.mk' Spin4.negativeSpinors y (ψ y))) :
    ContMDiff I (I.prod 𝓘(ℝ, Spin4.negativeSpinors)) ∞
      (fun y => TotalSpace.mk' Spin4.negativeSpinors y
        (rawBundleConnLap s.metric (Aₛ).negativeCovariantDerivative ψ y)) := by
  have h := (contMDiff_negativeNativeSpinorProjection s).comp
    (contMDiff_originalRawConnectionLaplacian s _
      ((contMDiff_negativeNativeSpinorInclusion s).comp hψ))
  apply h.congr
  intro y
  apply congrArg (fun z : V₋ y => TotalSpace.mk' Spin4.negativeSpinors y z)
  change rawBundleConnLap s.metric (Aₛ).negativeCovariantDerivative ψ y =
    negativeNativeSpinorProjection s y (rawBundleConnLap s.metric s.spinConnection
      (fun z => negativeNativeSpinorInclusion s z (ψ z)) y)
  rw [negativeNativeRawConnectionLaplacian_inclusion s ψ hψ,
    negativeNativeSpinorProjection_inclusion]

end Smoothability.SpinSpinCCompatibility
