import Continuation.SignatureRadialAlternating.LinearHom
import Continuation.SignatureRadialAlternating.BundleComp

/-! Smooth original alternating pullback to the unchanged center fiber. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x
private local instance (x : M) : FiniteDimensional ℝ (TangentSpace I x) :=
  inferInstanceAs (FiniteDimensional ℝ E)
/-- Radial pullback puts smooth alternating sections into the fixed center fiber.
One neighborhood works for every degree and section, and the section's original
regularity set is retained by intersection. -/
theorem radialTransportAlternatingPullback_contMDiffOn
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ radialTransportSectionDomain g p ∧
      ∀ (k : ℕ) (σ : ∀ y : M, TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ)
        (V : Set M),
        ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
          (fun y => (⟨y, σ y⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
            (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) V →
        ContMDiffOn I 𝓘(ℝ, TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) ∞
          (fun y => (σ y).compContinuousLinearMap
            (radialTransportLinearMapAt g p y).toContinuousLinearMap) (U ∩ V) := by
  obtain ⟨U, ho, hp, hD, hT⟩ := radialTransportLinearMapAt_contMDiffOn g p
  refine ⟨U, ho, hp, hD, ?_⟩
  intro k σ V hσ
  have hcomp := (hσ.mono (inter_subset_right : U ∩ V ⊆ V)).alternating_bundle_comp
    (hT.mono inter_subset_left)
  intro q hq
  have hc := (contMDiffWithinAt_totalSpace.mp (hcomp q hq)).2
  convert hc using 1
  funext y
  ext v
  rw [FiberBundle.trivializationAt_continuousAlternatingMap_apply]
  simp [ContinuousAlternatingMap.inCoordinates]

end DifferentialGeometry.Geometry.Riemannian.Variation
