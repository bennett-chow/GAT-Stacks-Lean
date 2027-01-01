import Continuation.DiracConnectionSmooth.All
import Continuation.SpinCCompatibility.Donor.SpinorL2Space4

/-! The actual original smooth L2 sections have smooth cotangent-Hom derivatives. -/
noncomputable section
open Bundle MeasureTheory IndexTheory.Index
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] (s : TangentSpinLift I M)
private local instance consumerBorel : MeasurableSpace M := borel M
private local instance consumerBorelSpace : BorelSpace M := ⟨rfl⟩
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

/-- The L2 norm tag is forgotten by the original map, preserving the actual section. -/
example (ψ : Spin4.PositiveSmoothL2 Cₛ s.metric) :
    ContMDiff I (I.prod 𝓘(ℝ, E4 →L[ℝ] Spin4.positiveSpinors)) ∞
      (fun x => (⟨x, (Aₛ).positiveCovariantDerivative
        (HermitianSectionL2.toSection I (riemannianVolumeMeasure I M s.metric) ψ) x⟩ :
        TotalSpace (E4 →L[ℝ] Spin4.positiveSpinors)
          (fun x => TangentSpace I x →L[ℝ] V₊ x))) :=
  contMDiff_positiveNativeConnection s
    (HermitianSectionL2.toSection I (riemannianVolumeMeasure I M s.metric) ψ).contMDiff

/-- The other chirality has the same actual Hom-valued smoothness conclusion. -/
example (ψ : Spin4.NegativeSmoothL2 Cₛ s.metric) :
    ContMDiff I (I.prod 𝓘(ℝ, E4 →L[ℝ] Spin4.negativeSpinors)) ∞
      (fun x => (⟨x, (Aₛ).negativeCovariantDerivative
        (HermitianSectionL2.toSection I (riemannianVolumeMeasure I M s.metric) ψ) x⟩ :
        TotalSpace (E4 →L[ℝ] Spin4.negativeSpinors)
          (fun x => TangentSpace I x →L[ℝ] V₋ x))) :=
  contMDiff_negativeNativeConnection s
    (HermitianSectionL2.toSection I (riemannianVolumeMeasure I M s.metric) ψ).contMDiff

end Smoothability.SpinSpinCCompatibility
