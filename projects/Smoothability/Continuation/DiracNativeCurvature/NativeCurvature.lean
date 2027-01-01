import Continuation.DiracChiralTransport.All

/-! The actual original curvature endomorphism on the native chiral bundles. -/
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

/-- Restrict the actual original curvature endomorphism through the fixed chiral maps. -/
def positiveNativeCurvatureEndomorphism (x : M) : V₊ x →L[ℝ] V₊ x :=
  ((positiveNativeSpinorProjection s x).restrictScalars ℝ).comp
    ((s.spinCurvatureEndomorphism x).comp
      ((positiveNativeSpinorInclusion s x).restrictScalars ℝ))

/-- The restricted potential uses exactly the original curvature and original bundle maps. -/
@[simp] theorem positiveNativeCurvatureEndomorphism_apply (x : M) (z : V₊ x) :
    positiveNativeCurvatureEndomorphism s x z =
      positiveNativeSpinorProjection s x
        (s.spinCurvatureEndomorphism x (positiveNativeSpinorInclusion s x z)) := rfl

/-- The actual positive potential is a smooth section of the original Hom bundle. -/
theorem contMDiff_positiveNativeCurvatureEndomorphism :
    ContMDiff I (I.prod 𝓘(ℝ, Spin4.positiveSpinors →L[ℝ] Spin4.positiveSpinors)) ∞
      (fun x => TotalSpace.mk' (Spin4.positiveSpinors →L[ℝ] Spin4.positiveSpinors) x
        (positiveNativeCurvatureEndomorphism s x)) := by
  apply (TauCeti.Manifold.contMDiff_hom_iff (I := I)
    (F := Spin4.positiveSpinors) (G := Spin4.positiveSpinors) (V := V₊) (W := V₊)
    (positiveNativeCurvatureEndomorphism s)).mpr
  intro ψ hψ
  exact (contMDiff_positiveNativeSpinorProjection s).comp
    (s.contMDiff_spinCurvatureEndomorphism.clm_bundle_apply
      ((contMDiff_positiveNativeSpinorInclusion s).comp hψ))

/-- Restrict the actual original curvature endomorphism through the fixed chiral maps. -/
def negativeNativeCurvatureEndomorphism (x : M) : V₋ x →L[ℝ] V₋ x :=
  ((negativeNativeSpinorProjection s x).restrictScalars ℝ).comp
    ((s.spinCurvatureEndomorphism x).comp
      ((negativeNativeSpinorInclusion s x).restrictScalars ℝ))

/-- The restricted potential uses exactly the original curvature and original bundle maps. -/
@[simp] theorem negativeNativeCurvatureEndomorphism_apply (x : M) (z : V₋ x) :
    negativeNativeCurvatureEndomorphism s x z =
      negativeNativeSpinorProjection s x
        (s.spinCurvatureEndomorphism x (negativeNativeSpinorInclusion s x z)) := rfl

/-- The actual negative potential is a smooth section of the original Hom bundle. -/
theorem contMDiff_negativeNativeCurvatureEndomorphism :
    ContMDiff I (I.prod 𝓘(ℝ, Spin4.negativeSpinors →L[ℝ] Spin4.negativeSpinors)) ∞
      (fun x => TotalSpace.mk' (Spin4.negativeSpinors →L[ℝ] Spin4.negativeSpinors) x
        (negativeNativeCurvatureEndomorphism s x)) := by
  apply (TauCeti.Manifold.contMDiff_hom_iff (I := I)
    (F := Spin4.negativeSpinors) (G := Spin4.negativeSpinors) (V := V₋) (W := V₋)
    (negativeNativeCurvatureEndomorphism s)).mpr
  intro ψ hψ
  exact (contMDiff_negativeNativeSpinorProjection s).comp
    (s.contMDiff_spinCurvatureEndomorphism.clm_bundle_apply
      ((contMDiff_negativeNativeSpinorInclusion s).comp hψ))

end Smoothability.SpinSpinCCompatibility
