import Continuation.DiracRawConnection.OriginalRough
import Smoothability.Topology.TangentSpinorCurvatureEndomorphism

/-! The original full-spinor square with its literal raw connection Laplacian. -/
noncomputable section
open Bundle Set IndexTheory.Index
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] (s : TangentSpinLift I M)
private local instance spinorAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
private local instance spinorSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
private local instance spinorBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
private local instance spinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance spinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- The original differential Dirac square has the raw principal part and actual curvature term. -/
theorem originalDiracSquare_eq_neg_raw_add_curvature
    (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y))) (x : M) :
    s.spinorDirac (s.spinorDirac ψ) x = -rawBundleConnLap s.metric s.spinConnection ψ x +
      s.spinCurvatureEndomorphism x (ψ x) :=
  (s.spinorDirac_sq ψ hψ x).trans
    (congrArg (fun z => z + s.spinCurvatureEndomorphism x (ψ x))
      (originalRoughLaplacian_eq_neg_raw s ψ hψ x))

/-- The actual raw operator maps original smooth full-spinor sections to smooth sections. -/
theorem contMDiff_originalRawConnectionLaplacian
    (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y))) :
    ContMDiff I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => TotalSpace.mk' S y (rawBundleConnLap s.metric s.spinConnection ψ y)) := by
  have h := (s.contMDiff_spinorRoughLaplacian ψ hψ).neg_section
  apply h.congr
  intro y
  congr 1
  change rawBundleConnLap s.metric s.spinConnection ψ y = -s.spinorRoughLaplacian ψ hψ y
  simpa only [neg_neg] using
    (congrArg Neg.neg (originalRoughLaplacian_eq_neg_raw s ψ hψ y)).symm

end Smoothability.SpinSpinCCompatibility
