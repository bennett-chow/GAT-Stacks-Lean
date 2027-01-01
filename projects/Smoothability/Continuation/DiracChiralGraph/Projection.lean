import Continuation.DiracNativeCurvature.NativeSquare
import Continuation.DiracGaussianResidual.Linearity

/-! The original raw and curvature-corrected operators commute with both chiral projections. -/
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

private local instance fullFiberNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance fullFiberReal (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
private local instance fullFiberFinite (x : M) : FiniteDimensional ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (FiniteDimensional ℝ S)

private local instance positiveFiberAdd (x : M) : IsTopologicalAddGroup (V₊ x) :=
  inferInstanceAs (IsTopologicalAddGroup Spin4.positiveSpinors)
private local instance negativeFiberAdd (x : M) : IsTopologicalAddGroup (V₋ x) :=
  inferInstanceAs (IsTopologicalAddGroup Spin4.negativeSpinors)
private local instance positiveFiberSMul (x : M) : ContinuousSMul ℝ (V₊ x) :=
  inferInstanceAs (ContinuousSMul ℝ Spin4.positiveSpinors)
private local instance negativeFiberSMul (x : M) : ContinuousSMul ℝ (V₋ x) :=
  inferInstanceAs (ContinuousSMul ℝ Spin4.negativeSpinors)

private theorem original_raw_chiral_decomposition (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y))) (x : M) :
    rawBundleConnLap s.metric s.spinConnection ψ x =
      positiveNativeSpinorInclusion s x
        (rawBundleConnLap s.metric (Aₛ).positiveCovariantDerivative
          (fun y => positiveNativeSpinorProjection s y (ψ y)) x) +
      negativeNativeSpinorInclusion s x
        (rawBundleConnLap s.metric (Aₛ).negativeCovariantDerivative
          (fun y => negativeNativeSpinorProjection s y (ψ y)) x) := by
  have hp := (contMDiff_positiveNativeSpinorProjection s).comp hψ
  have hn := (contMDiff_negativeNativeSpinorProjection s).comp hψ
  have hip := (contMDiff_positiveNativeSpinorInclusion s).comp hp
  have hin := (contMDiff_negativeNativeSpinorInclusion s).comp hn
  dsimp only [Function.comp_def] at hp hn hip hin
  have heq : ψ = (fun y => positiveNativeSpinorInclusion s y
      (positiveNativeSpinorProjection s y (ψ y))) +
      (fun y => negativeNativeSpinorInclusion s y
        (negativeNativeSpinorProjection s y (ψ y))) := by
    funext y
    exact (nativeSpinorInclusions_projections_add s y (ψ y)).symm
  calc
    _ = rawBundleConnLap s.metric s.spinConnection
        ((fun y => positiveNativeSpinorInclusion s y
          (positiveNativeSpinorProjection s y (ψ y))) +
        (fun y => negativeNativeSpinorInclusion s y
          (negativeNativeSpinorProjection s y (ψ y)))) x :=
      congrArg (fun σ => rawBundleConnLap s.metric s.spinConnection σ x) heq
    _ = _ := by
      rw [rawBundleConnLap_add_at s.metric s.spinConnection s.spinConnection_contMDiff
        ((hip x).of_le (by simp)) ((hin x).of_le (by simp)),
        positiveNativeRawConnectionLaplacian_inclusion s _ hp,
        negativeNativeRawConnectionLaplacian_inclusion s _ hn]

/-- Projecting the original full raw Laplacian gives the literal positive native raw Laplacian. -/
theorem positiveNativeRawConnectionLaplacian_projection (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y))) (x : M) :
    positiveNativeSpinorProjection s x (rawBundleConnLap s.metric s.spinConnection ψ x) =
      rawBundleConnLap s.metric (Aₛ).positiveCovariantDerivative
        (fun y => positiveNativeSpinorProjection s y (ψ y)) x := by
  rw [original_raw_chiral_decomposition s ψ hψ, map_add,
    positiveNativeSpinorProjection_inclusion, positiveNativeSpinorProjection_negativeInclusion,
    add_zero]

/-- Projecting the original full raw Laplacian gives the literal negative native raw Laplacian. -/
theorem negativeNativeRawConnectionLaplacian_projection (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y))) (x : M) :
    negativeNativeSpinorProjection s x (rawBundleConnLap s.metric s.spinConnection ψ x) =
      rawBundleConnLap s.metric (Aₛ).negativeCovariantDerivative
        (fun y => negativeNativeSpinorProjection s y (ψ y)) x := by
  rw [original_raw_chiral_decomposition s ψ hψ, map_add,
    negativeNativeSpinorProjection_positiveInclusion, negativeNativeSpinorProjection_inclusion,
    zero_add]

/-- The actual positive projection intertwines the original raw-minus-curvature heat operator. -/
theorem positiveNativeConnectionLaplace_projection (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y))) (x : M) :
    positiveNativeSpinorProjection s x
        (rawBundleConnLap s.metric s.spinConnection ψ x -
          s.spinCurvatureEndomorphism x (ψ x)) =
      rawBundleConnLap s.metric (Aₛ).positiveCovariantDerivative
        (fun y => positiveNativeSpinorProjection s y (ψ y)) x -
      positiveNativeCurvatureEndomorphism s x (positiveNativeSpinorProjection s x (ψ x)) := by
  rw [map_sub, positiveNativeRawConnectionLaplacian_projection s ψ hψ,
    positiveNativeCurvatureEndomorphism_projection]

/-- The actual negative projection intertwines the original raw-minus-curvature heat operator. -/
theorem negativeNativeConnectionLaplace_projection (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y))) (x : M) :
    negativeNativeSpinorProjection s x
        (rawBundleConnLap s.metric s.spinConnection ψ x -
          s.spinCurvatureEndomorphism x (ψ x)) =
      rawBundleConnLap s.metric (Aₛ).negativeCovariantDerivative
        (fun y => negativeNativeSpinorProjection s y (ψ y)) x -
      negativeNativeCurvatureEndomorphism s x (negativeNativeSpinorProjection s x (ψ x)) := by
  rw [map_sub, negativeNativeRawConnectionLaplacian_projection s ψ hψ,
    negativeNativeCurvatureEndomorphism_projection]

end Smoothability.SpinSpinCCompatibility
