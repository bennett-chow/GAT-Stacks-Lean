import Continuation.DiracComplexCurvature.OriginalComplex
import Continuation.DiracNativeCurvature.NativePreservation

/-! The actual native curvature restrictions as complex continuous linear maps. -/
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
  [T2Space M] (s : TangentSpinLift I M)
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

/-- The same original positive curvature, bundled complex-linearly. -/
def positiveNativeComplexCurvature (x : M) : V₊ x →L[ℂ] V₊ x :=
  (positiveNativeSpinorProjection s x).comp
    ((s.complexSpinCurvatureEndomorphism x).comp (positiveNativeSpinorInclusion s x))

/-- Forgetting complex linearity recovers exactly the original native real potential. -/
@[simp] theorem positiveNativeComplexCurvature_restrictScalars (x : M) :
    (positiveNativeComplexCurvature s x).restrictScalars ℝ =
      positiveNativeCurvatureEndomorphism s x := rfl

/-- The complex and real potentials have exactly the same original fiber values. -/
@[simp] theorem positiveNativeComplexCurvature_apply (x : M) (z : V₊ x) :
    positiveNativeComplexCurvature s x z = positiveNativeCurvatureEndomorphism s x z := rfl

/-- The actual positive complex potential discards no original curvature component. -/
theorem positiveNativeComplexCurvature_inclusion (x : M) (z : V₊ x) :
    positiveNativeSpinorInclusion s x (positiveNativeComplexCurvature s x z) =
      s.complexSpinCurvatureEndomorphism x (positiveNativeSpinorInclusion s x z) :=
  positiveNativeCurvatureEndomorphism_inclusion s x z

/-- Projection of the original complex curvature gives the actual positive complex potential. -/
theorem positiveNativeComplexCurvature_projection (x : M) (z : s.spinorCore.Fiber x) :
    positiveNativeSpinorProjection s x (s.complexSpinCurvatureEndomorphism x z) =
      positiveNativeComplexCurvature s x (positiveNativeSpinorProjection s x z) :=
  positiveNativeCurvatureEndomorphism_projection s x z

/-- The positive complex potential acts smoothly jointly in the original base and fiber. -/
theorem contMDiff_positiveNativeComplexCurvature_apply :
    ContMDiff (I.prod 𝓘(ℝ, Spin4.positiveSpinors)) (I.prod 𝓘(ℝ, Spin4.positiveSpinors)) ∞
      (fun p : TotalSpace Spin4.positiveSpinors V₊ =>
        TotalSpace.mk' Spin4.positiveSpinors p.proj
          (positiveNativeComplexCurvature s p.proj p.2)) :=
  ((contMDiff_positiveNativeCurvatureEndomorphism s).comp
    (contMDiff_proj (F := Spin4.positiveSpinors) V₊)).clm_bundle_apply
    contMDiff_id

/-- The same original negative curvature, bundled complex-linearly. -/
def negativeNativeComplexCurvature (x : M) : V₋ x →L[ℂ] V₋ x :=
  (negativeNativeSpinorProjection s x).comp
    ((s.complexSpinCurvatureEndomorphism x).comp (negativeNativeSpinorInclusion s x))

/-- Forgetting complex linearity recovers exactly the original native real potential. -/
@[simp] theorem negativeNativeComplexCurvature_restrictScalars (x : M) :
    (negativeNativeComplexCurvature s x).restrictScalars ℝ =
      negativeNativeCurvatureEndomorphism s x := rfl

/-- The complex and real potentials have exactly the same original fiber values. -/
@[simp] theorem negativeNativeComplexCurvature_apply (x : M) (z : V₋ x) :
    negativeNativeComplexCurvature s x z = negativeNativeCurvatureEndomorphism s x z := rfl

/-- The actual negative complex potential discards no original curvature component. -/
theorem negativeNativeComplexCurvature_inclusion (x : M) (z : V₋ x) :
    negativeNativeSpinorInclusion s x (negativeNativeComplexCurvature s x z) =
      s.complexSpinCurvatureEndomorphism x (negativeNativeSpinorInclusion s x z) :=
  negativeNativeCurvatureEndomorphism_inclusion s x z

/-- Projection of the original complex curvature gives the actual negative complex potential. -/
theorem negativeNativeComplexCurvature_projection (x : M) (z : s.spinorCore.Fiber x) :
    negativeNativeSpinorProjection s x (s.complexSpinCurvatureEndomorphism x z) =
      negativeNativeComplexCurvature s x (negativeNativeSpinorProjection s x z) :=
  negativeNativeCurvatureEndomorphism_projection s x z

/-- The negative complex potential acts smoothly jointly in the original base and fiber. -/
theorem contMDiff_negativeNativeComplexCurvature_apply :
    ContMDiff (I.prod 𝓘(ℝ, Spin4.negativeSpinors)) (I.prod 𝓘(ℝ, Spin4.negativeSpinors)) ∞
      (fun p : TotalSpace Spin4.negativeSpinors V₋ =>
        TotalSpace.mk' Spin4.negativeSpinors p.proj
          (negativeNativeComplexCurvature s p.proj p.2)) :=
  ((contMDiff_negativeNativeCurvatureEndomorphism s).comp
    (contMDiff_proj (F := Spin4.negativeSpinors) V₋)).clm_bundle_apply
    contMDiff_id

/-- The original full complex curvature is the sum of its two actual chiral blocks. -/
theorem nativeComplexCurvatures_reconstruct (x : M) (z : s.spinorCore.Fiber x) :
    positiveNativeSpinorInclusion s x
        (positiveNativeComplexCurvature s x (positiveNativeSpinorProjection s x z)) +
      negativeNativeSpinorInclusion s x
        (negativeNativeComplexCurvature s x (negativeNativeSpinorProjection s x z)) =
      s.complexSpinCurvatureEndomorphism x z :=
  nativeCurvatureEndomorphisms_reconstruct s x z

end Smoothability.SpinSpinCCompatibility
