import Continuation.DiracChiralGraph.SmoothProjection

/-! The literal full-spinor residual projects to the original chiral smooth forcing equation. -/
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
  [CompactSpace M] [T2Space M] [I.Boundaryless] (s : TangentSpinLift I M)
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

private local instance originalBorel : MeasurableSpace M := borel M
private local instance originalBorelSpace : BorelSpace M := ⟨rfl⟩

local notation "S₊" => Spin4.PositiveSmoothL2 Cₛ s.metric
local notation "S₋" => Spin4.NegativeSmoothL2 Cₛ s.metric
local notation "e₊" => Spin4.positiveSmoothEmbedding Cₛ s.metric
local notation "e₋" => Spin4.negativeSmoothEmbedding Cₛ s.metric


/-- The literal original residual is the projected time derivative plus the original
chiral Dirac square. This fixes the sign of the actual forcing equation. -/
theorem positiveNativeSmoothL2Projection_residual (ψ ψ' r : s.SmoothSpinorL2)
    (hr : ∀ x, s.toSpinorSection r x = s.toSpinorSection ψ' x -
      (rawBundleConnLap s.metric s.spinConnection (s.toSpinorSection ψ) x -
        s.spinCurvatureEndomorphism x (s.toSpinorSection ψ x))) :
    positiveNativeSmoothL2Projection s r =
      positiveNativeSmoothL2Projection s ψ' +
        positiveSmoothDiracSquare s (positiveNativeSmoothL2Projection s ψ) := by
  have hL : positiveNativeSmoothL2Projection s r =
      positiveNativeSmoothL2Projection s ψ' -
        positiveSmoothConnectionLaplace s (positiveNativeSmoothL2Projection s ψ) := by
    apply ContMDiffSection.ext
    intro x
    change positiveNativeSpinorProjection s x (s.toSpinorSection r x) =
      positiveNativeSpinorProjection s x (s.toSpinorSection ψ' x) -
        HermitianSectionL2.toSection I _
          (positiveSmoothConnectionLaplace s (positiveNativeSmoothL2Projection s ψ)) x
    rw [hr x, map_sub]
    congr 1
    have hp : (HermitianSectionL2.toSection I _
        (positiveNativeSmoothL2Projection s ψ) : ∀ y, V₊ y) =
        (fun y => positiveNativeSpinorProjection s y (s.toSpinorSection ψ y)) := rfl
    rw [positiveSmoothConnectionLaplace_apply, hp]
    exact positiveNativeConnectionLaplace_projection s
      (s.toSpinorSection ψ) (s.toSpinorSection ψ).contMDiff x
  simpa only [positiveSmoothConnectionLaplace_eq_neg_square, LinearMap.neg_apply,
    sub_neg_eq_add] using hL

/-- The literal original residual is the projected time derivative plus the original
chiral Dirac square. This fixes the sign of the actual forcing equation. -/
theorem negativeNativeSmoothL2Projection_residual (ψ ψ' r : s.SmoothSpinorL2)
    (hr : ∀ x, s.toSpinorSection r x = s.toSpinorSection ψ' x -
      (rawBundleConnLap s.metric s.spinConnection (s.toSpinorSection ψ) x -
        s.spinCurvatureEndomorphism x (s.toSpinorSection ψ x))) :
    negativeNativeSmoothL2Projection s r =
      negativeNativeSmoothL2Projection s ψ' +
        negativeSmoothDiracSquare s (negativeNativeSmoothL2Projection s ψ) := by
  have hL : negativeNativeSmoothL2Projection s r =
      negativeNativeSmoothL2Projection s ψ' -
        negativeSmoothConnectionLaplace s (negativeNativeSmoothL2Projection s ψ) := by
    apply ContMDiffSection.ext
    intro x
    change negativeNativeSpinorProjection s x (s.toSpinorSection r x) =
      negativeNativeSpinorProjection s x (s.toSpinorSection ψ' x) -
        HermitianSectionL2.toSection I _
          (negativeSmoothConnectionLaplace s (negativeNativeSmoothL2Projection s ψ)) x
    rw [hr x, map_sub]
    congr 1
    have hp : (HermitianSectionL2.toSection I _
        (negativeNativeSmoothL2Projection s ψ) : ∀ y, V₋ y) =
        (fun y => negativeNativeSpinorProjection s y (s.toSpinorSection ψ y)) := rfl
    rw [negativeSmoothConnectionLaplace_apply, hp]
    exact negativeNativeConnectionLaplace_projection s
      (s.toSpinorSection ψ) (s.toSpinorSection ψ).contMDiff x
  simpa only [negativeSmoothConnectionLaplace_eq_neg_square, LinearMap.neg_apply,
    sub_neg_eq_add] using hL

end Smoothability.SpinSpinCCompatibility
