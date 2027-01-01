import Continuation.DiracConnectionSmooth.ChiralConnectionSmooth

/-! Smoothness of the actual Spin-induced chiral covariant derivatives. -/
noncomputable section
open Bundle Set IndexTheory.Index
open scoped Manifold ContDiff Topology
namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)
local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "Aₛ" => spinCConnectionForms s.smoothFrameLiftCover
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)

private local instance positiveFiberTopologicalAddGroup : ∀ x, IsTopologicalAddGroup (V₊ x) :=
  fun _ => inferInstanceAs (IsTopologicalAddGroup Spin4.positiveSpinors)
private local instance negativeFiberTopologicalAddGroup : ∀ x, IsTopologicalAddGroup (V₋ x) :=
  fun _ => inferInstanceAs (IsTopologicalAddGroup Spin4.negativeSpinors)
private local instance positiveFiberContinuousSMul : ∀ x, ContinuousSMul ℝ (V₊ x) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ Spin4.positiveSpinors)
private local instance negativeFiberContinuousSMul : ∀ x, ContinuousSMul ℝ (V₋ x) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ Spin4.negativeSpinors)

/-- The actual original positive connection has the standard smooth connection property. -/
theorem positiveNativeConnection_contMDiff :
    (Aₛ).positiveCovariantDerivative.ContMDiffCovariantDerivative ∞ :=
  Spin4.BundleConnectionSmooth4.positiveCovariantDerivative_contMDiff Aₛ s.metric
    (metricCoframe s.smoothFrameLiftCover) (spinCFrameRegularity s.smoothFrameLiftCover)

/-- A smooth original positive section has a smooth original cotangent-Hom derivative. -/
theorem contMDiff_positiveNativeConnection {ψ : ∀ x, V₊ x}
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, Spin4.positiveSpinors)) ∞
      (fun x => TotalSpace.mk' Spin4.positiveSpinors x (ψ x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E4 →L[ℝ] Spin4.positiveSpinors)) ∞
      (fun x => (⟨x, (Aₛ).positiveCovariantDerivative ψ x⟩ :
        TotalSpace (E4 →L[ℝ] Spin4.positiveSpinors)
          (fun x => TangentSpace I x →L[ℝ] V₊ x))) :=
  Spin4.BundleConnectionSmooth4.contMDiff_positiveCovariantDerivative Aₛ s.metric
    (metricCoframe s.smoothFrameLiftCover) (spinCFrameRegularity s.smoothFrameLiftCover) hψ

/-- The actual original negative connection has the standard smooth connection property. -/
theorem negativeNativeConnection_contMDiff :
    (Aₛ).negativeCovariantDerivative.ContMDiffCovariantDerivative ∞ :=
  Spin4.BundleConnectionSmooth4.negativeCovariantDerivative_contMDiff Aₛ s.metric
    (metricCoframe s.smoothFrameLiftCover) (spinCFrameRegularity s.smoothFrameLiftCover)

/-- A smooth original negative section has a smooth original cotangent-Hom derivative. -/
theorem contMDiff_negativeNativeConnection {ψ : ∀ x, V₋ x}
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, Spin4.negativeSpinors)) ∞
      (fun x => TotalSpace.mk' Spin4.negativeSpinors x (ψ x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E4 →L[ℝ] Spin4.negativeSpinors)) ∞
      (fun x => (⟨x, (Aₛ).negativeCovariantDerivative ψ x⟩ :
        TotalSpace (E4 →L[ℝ] Spin4.negativeSpinors)
          (fun x => TangentSpace I x →L[ℝ] V₋ x))) :=
  Spin4.BundleConnectionSmooth4.contMDiff_negativeCovariantDerivative Aₛ s.metric
    (metricCoframe s.smoothFrameLiftCover) (spinCFrameRegularity s.smoothFrameLiftCover) hψ

end Smoothability.SpinSpinCCompatibility
