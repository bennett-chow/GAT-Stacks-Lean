import Continuation.DiracNativeCurvature.NativeCurvature
import Continuation.DiracNativeCurvature.OriginalChirality

/-! Faithful native restrictions and block decomposition of the original curvature. -/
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

/-- The actual positive curvature restriction discards no component of the original K. -/
theorem positiveNativeCurvatureEndomorphism_inclusion (x : M) (z : V₊ x) :
    positiveNativeSpinorInclusion s x (positiveNativeCurvatureEndomorphism s x z) =
      s.spinCurvatureEndomorphism x (positiveNativeSpinorInclusion s x z) := by
  have hm := s.spinCurvatureEndomorphism_positive_mem x ((positiveFiberEquiv s x).symm z)
  let w := s.spinCurvatureEndomorphism x (positiveNativeSpinorInclusion s x z)
  have hp : (positiveChiralProjection w : S) = w :=
    congrArg (fun q : E₊ => (q : S))
      (positiveChiralProjection_self (⟨w, hm⟩ : E₊))
  exact (congrArg (fun q : (s.chiralSpinorCore 1).Fiber x => ((id (α := E₊) q) : S))
    ((positiveFiberEquiv s x).symm_apply_apply (positiveChiralProjection w))).trans hp

/-- Original curvature has no negative component on the actual positive native subbundle. -/
theorem negativeProjection_curvature_positiveInclusion (x : M) (z : V₊ x) :
    negativeNativeSpinorProjection s x
      (s.spinCurvatureEndomorphism x (positiveNativeSpinorInclusion s x z)) = 0 :=
  (congrArg (negativeNativeSpinorProjection s x)
    (positiveNativeCurvatureEndomorphism_inclusion s x z)).symm.trans
      (negativeNativeSpinorProjection_positiveInclusion s x
        (positiveNativeCurvatureEndomorphism s x z))

/-- The actual negative curvature restriction discards no component of the original K. -/
theorem negativeNativeCurvatureEndomorphism_inclusion (x : M) (z : V₋ x) :
    negativeNativeSpinorInclusion s x (negativeNativeCurvatureEndomorphism s x z) =
      s.spinCurvatureEndomorphism x (negativeNativeSpinorInclusion s x z) := by
  have hm := s.spinCurvatureEndomorphism_negative_mem x ((negativeFiberEquiv s x).symm z)
  let w := s.spinCurvatureEndomorphism x (negativeNativeSpinorInclusion s x z)
  have hp : (negativeChiralProjection w : S) = w :=
    congrArg (fun q : E₋ => (q : S))
      (negativeChiralProjection_self (⟨w, hm⟩ : E₋))
  exact (congrArg (fun q : (s.chiralSpinorCore (-1)).Fiber x => ((id (α := E₋) q) : S))
    ((negativeFiberEquiv s x).symm_apply_apply (negativeChiralProjection w))).trans hp

/-- Original curvature has no positive component on the actual negative native subbundle. -/
theorem positiveProjection_curvature_negativeInclusion (x : M) (z : V₋ x) :
    positiveNativeSpinorProjection s x
      (s.spinCurvatureEndomorphism x (negativeNativeSpinorInclusion s x z)) = 0 :=
  (congrArg (positiveNativeSpinorProjection s x)
    (negativeNativeCurvatureEndomorphism_inclusion s x z)).symm.trans
      (positiveNativeSpinorProjection_negativeInclusion s x
        (negativeNativeCurvatureEndomorphism s x z))

/-- Projecting original curvature agrees with the actual positive restricted endomorphism. -/
theorem positiveNativeCurvatureEndomorphism_projection (x : M) (z : s.spinorCore.Fiber x) :
    positiveNativeSpinorProjection s x (s.spinCurvatureEndomorphism x z) =
      positiveNativeCurvatureEndomorphism s x (positiveNativeSpinorProjection s x z) := by
  have h := congrArg (fun w => positiveNativeSpinorProjection s x
    (s.spinCurvatureEndomorphism x w)) (nativeSpinorInclusions_projections_add s x z)
  rw [map_add, map_add, positiveProjection_curvature_negativeInclusion, add_zero] at h
  exact h.symm

/-- Projecting original curvature agrees with the actual negative restricted endomorphism. -/
theorem negativeNativeCurvatureEndomorphism_projection (x : M) (z : s.spinorCore.Fiber x) :
    negativeNativeSpinorProjection s x (s.spinCurvatureEndomorphism x z) =
      negativeNativeCurvatureEndomorphism s x (negativeNativeSpinorProjection s x z) := by
  have h := congrArg (fun w => negativeNativeSpinorProjection s x
    (s.spinCurvatureEndomorphism x w)) (nativeSpinorInclusions_projections_add s x z)
  rw [map_add, map_add, negativeProjection_curvature_positiveInclusion, zero_add] at h
  exact h.symm

/-- The two faithful native curvature restrictions reconstruct the whole original endomorphism. -/
theorem nativeCurvatureEndomorphisms_reconstruct (x : M) (z : s.spinorCore.Fiber x) :
    positiveNativeSpinorInclusion s x
        (positiveNativeCurvatureEndomorphism s x (positiveNativeSpinorProjection s x z)) +
      negativeNativeSpinorInclusion s x
        (negativeNativeCurvatureEndomorphism s x (negativeNativeSpinorProjection s x z)) =
      s.spinCurvatureEndomorphism x z := by
  rw [positiveNativeCurvatureEndomorphism_inclusion,
    negativeNativeCurvatureEndomorphism_inclusion, ← map_add,
    nativeSpinorInclusions_projections_add]

end Smoothability.SpinSpinCCompatibility
