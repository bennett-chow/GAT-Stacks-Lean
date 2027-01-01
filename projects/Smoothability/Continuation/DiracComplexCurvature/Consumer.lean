import Continuation.DiracComplexCurvature.All
import Mathlib.LinearAlgebra.Trace

/-! The actual complex curvature trace splits into its original native chiral blocks. -/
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

-- This trace identity needs the separately proved complex linearity of the actual curvature.
example (x : M) :
    LinearMap.trace ℂ (s.spinorCore.Fiber x) (s.complexSpinCurvatureEndomorphism x).toLinearMap =
      LinearMap.trace ℂ (V₊ x) (positiveNativeComplexCurvature s x).toLinearMap +
        LinearMap.trace ℂ (V₋ x) (negativeNativeComplexCurvature s x).toLinearMap := by
  let : FiniteDimensional ℂ (s.spinorCore.Fiber x) :=
    inferInstanceAs (FiniteDimensional ℂ S)
  let : FiniteDimensional ℂ (V₊ x) :=
    inferInstanceAs (FiniteDimensional ℂ Spin4.positiveSpinors)
  let : FiniteDimensional ℂ (V₋ x) :=
    inferInstanceAs (FiniteDimensional ℂ Spin4.negativeSpinors)
  let p := (positiveNativeSpinorProjection s x).toLinearMap
  let q := (negativeNativeSpinorProjection s x).toLinearMap
  let i := (positiveNativeSpinorInclusion s x).toLinearMap
  let j := (negativeNativeSpinorInclusion s x).toLinearMap
  let k := (positiveNativeComplexCurvature s x).toLinearMap
  let l := (negativeNativeComplexCurvature s x).toLinearMap
  have hk : (s.complexSpinCurvatureEndomorphism x).toLinearMap =
      (i.comp k).comp p + (j.comp l).comp q := by
    ext z
    exact (nativeComplexCurvatures_reconstruct s x z).symm
  have hp : p.comp (i.comp k) = k := by
    ext z
    exact positiveNativeSpinorProjection_inclusion s x (positiveNativeComplexCurvature s x z)
  have hq : q.comp (j.comp l) = l := by
    ext z
    exact negativeNativeSpinorProjection_inclusion s x (negativeNativeComplexCurvature s x z)
  rw [hk, map_add, LinearMap.trace_comp_comm' p (i.comp k),
    LinearMap.trace_comp_comm' q (j.comp l), hp, hq]

end Smoothability.SpinSpinCCompatibility
