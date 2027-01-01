import Continuation.DiracNativeCurvature.NativeSquare
import Continuation.DiracH2Generator.All

/-! The original smooth graph square equals minus the literal connection Laplacian. -/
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

private local instance originalBorel : MeasurableSpace M := borel M
private local instance originalBorelSpace : BorelSpace M := ⟨rfl⟩
local notation "S₊" => Spin4.PositiveSmoothL2 Cₛ s.metric
local notation "S₋" => Spin4.NegativeSmoothL2 Cₛ s.metric

/-- The existing original smooth graph square evaluates to the actual raw-plus-potential formula. -/
theorem positiveSmoothDiracSquare_eq_neg_raw_add_curvature (ψ : S₊) (x : M) :
    HermitianSectionL2.toSection I _ (positiveSmoothDiracSquare s ψ) x =
      -rawBundleConnLap s.metric (Aₛ).positiveCovariantDerivative
        (HermitianSectionL2.toSection I _ ψ) x +
      positiveNativeCurvatureEndomorphism s x (HermitianSectionL2.toSection I _ ψ x) :=
  nativeDiracSquarePlus_eq_neg_raw_add_curvature s
    (HermitianSectionL2.toSection I _ ψ) (HermitianSectionL2.toSection I _ ψ).contMDiff x

/-- Bundle the literal raw-minus-original-curvature expression on original smooth L2 sections.
The established graph square supplies only its complex-linearity proof. -/
def positiveSmoothConnectionLaplace : S₊ →ₗ[ℂ] S₊ :=
  (-positiveSmoothDiracSquare s).copy
    (fun ψ => ⟨fun x => rawBundleConnLap s.metric (Aₛ).positiveCovariantDerivative
      (HermitianSectionL2.toSection I _ ψ) x -
        positiveNativeCurvatureEndomorphism s x (HermitianSectionL2.toSection I _ ψ x),
      contMDiff_positiveNativeConnectionLaplace s
        (HermitianSectionL2.toSection I _ ψ) (HermitianSectionL2.toSection I _ ψ).contMDiff⟩)
    (by
      funext ψ
      apply ContMDiffSection.ext
      intro x
      exact positiveNativeConnectionLaplace_eq_neg_diracSquare s
        (HermitianSectionL2.toSection I _ ψ) (HermitianSectionL2.toSection I _ ψ).contMDiff x)

/-- The bundled operator's value is literally the original raw trace minus original curvature. -/
@[simp] theorem positiveSmoothConnectionLaplace_apply (ψ : S₊) (x : M) :
    HermitianSectionL2.toSection I _ (positiveSmoothConnectionLaplace s ψ) x =
      rawBundleConnLap s.metric (Aₛ).positiveCovariantDerivative
        (HermitianSectionL2.toSection I _ ψ) x -
      positiveNativeCurvatureEndomorphism s x (HermitianSectionL2.toSection I _ ψ x) := rfl

/-- The literal connection Laplacian has precisely the negative original smooth graph square. -/
theorem positiveSmoothConnectionLaplace_eq_neg_square :
    positiveSmoothConnectionLaplace s = -positiveSmoothDiracSquare s :=
  LinearMap.copy_eq _ _ _

/-- The squared shifted graph polynomial has the original raw-Laplacian expansion. -/
theorem positiveSmoothDiracSquare_shifted_sq (ψ : S₊) :
    ((1 + positiveSmoothDiracSquare s : S₊ →ₗ[ℂ] S₊) ^ 2) ψ =
      ψ - (2 : ℂ) • positiveSmoothConnectionLaplace s ψ +
        positiveSmoothConnectionLaplace s (positiveSmoothConnectionLaplace s ψ) := by
  rw [positiveSmoothConnectionLaplace_eq_neg_square]
  simp only [pow_two, Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply,
    LinearMap.neg_apply, map_add, map_neg]
  module

/-- The existing original smooth graph square evaluates to the actual raw-plus-potential formula. -/
theorem negativeSmoothDiracSquare_eq_neg_raw_add_curvature (ψ : S₋) (x : M) :
    HermitianSectionL2.toSection I _ (negativeSmoothDiracSquare s ψ) x =
      -rawBundleConnLap s.metric (Aₛ).negativeCovariantDerivative
        (HermitianSectionL2.toSection I _ ψ) x +
      negativeNativeCurvatureEndomorphism s x (HermitianSectionL2.toSection I _ ψ x) :=
  nativeDiracSquareMinus_eq_neg_raw_add_curvature s
    (HermitianSectionL2.toSection I _ ψ) (HermitianSectionL2.toSection I _ ψ).contMDiff x

/-- Bundle the literal raw-minus-original-curvature expression on original smooth L2 sections.
The established graph square supplies only its complex-linearity proof. -/
def negativeSmoothConnectionLaplace : S₋ →ₗ[ℂ] S₋ :=
  (-negativeSmoothDiracSquare s).copy
    (fun ψ => ⟨fun x => rawBundleConnLap s.metric (Aₛ).negativeCovariantDerivative
      (HermitianSectionL2.toSection I _ ψ) x -
        negativeNativeCurvatureEndomorphism s x (HermitianSectionL2.toSection I _ ψ x),
      contMDiff_negativeNativeConnectionLaplace s
        (HermitianSectionL2.toSection I _ ψ) (HermitianSectionL2.toSection I _ ψ).contMDiff⟩)
    (by
      funext ψ
      apply ContMDiffSection.ext
      intro x
      exact negativeNativeConnectionLaplace_eq_neg_diracSquare s
        (HermitianSectionL2.toSection I _ ψ) (HermitianSectionL2.toSection I _ ψ).contMDiff x)

/-- The bundled operator's value is literally the original raw trace minus original curvature. -/
@[simp] theorem negativeSmoothConnectionLaplace_apply (ψ : S₋) (x : M) :
    HermitianSectionL2.toSection I _ (negativeSmoothConnectionLaplace s ψ) x =
      rawBundleConnLap s.metric (Aₛ).negativeCovariantDerivative
        (HermitianSectionL2.toSection I _ ψ) x -
      negativeNativeCurvatureEndomorphism s x (HermitianSectionL2.toSection I _ ψ x) := rfl

/-- The literal connection Laplacian has precisely the negative original smooth graph square. -/
theorem negativeSmoothConnectionLaplace_eq_neg_square :
    negativeSmoothConnectionLaplace s = -negativeSmoothDiracSquare s :=
  LinearMap.copy_eq _ _ _

/-- The squared shifted graph polynomial has the original raw-Laplacian expansion. -/
theorem negativeSmoothDiracSquare_shifted_sq (ψ : S₋) :
    ((1 + negativeSmoothDiracSquare s : S₋ →ₗ[ℂ] S₋) ^ 2) ψ =
      ψ - (2 : ℂ) • negativeSmoothConnectionLaplace s ψ +
        negativeSmoothConnectionLaplace s (negativeSmoothConnectionLaplace s ψ) := by
  rw [negativeSmoothConnectionLaplace_eq_neg_square]
  simp only [pow_two, Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply,
    LinearMap.neg_apply, map_add, map_neg]
  module

end Smoothability.SpinSpinCCompatibility
