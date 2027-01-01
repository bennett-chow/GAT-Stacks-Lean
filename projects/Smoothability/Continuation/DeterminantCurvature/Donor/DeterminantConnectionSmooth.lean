import Continuation.DeterminantCurvature.Donor.ConnectionSmoothCore
import Continuation.SpinCCompatibility.Donor.SpinCConnectionDescent
import Continuation.DeterminantCurvature.Donor.DeterminantOperatorOverlap

/-! # Smoothness of the original supplied determinant connection -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.DeterminantCurvatureVariation4
open Bundle Set Filter DifferentialGeometry
open Spin4
open scoped Manifold ContDiff Topology
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}

private instance : ∀ x, IsTopologicalAddGroup (C.determinantRealCore.Fiber x) :=
  fun _ => inferInstanceAs (IsTopologicalAddGroup ℂ)
private instance : ∀ x, ContinuousSMul ℝ (C.determinantRealCore.Fiber x) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ ℂ)
private instance : ∀ x, IsTopologicalAddGroup (C.determinantCore.Fiber x) :=
  fun _ => inferInstanceAs (IsTopologicalAddGroup ℂ)
private instance : ∀ x, ContinuousSMul ℝ (C.determinantCore.Fiber x) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ ℂ)
private instance (i : ι) : MemTrivializationAtlas (C.determinantCore.localTriv i) := ⟨⟨i,rfl⟩⟩

/-- Smooth moving-frame determinant components give smoothness of the actual
descended determinant connection, on its original line bundle. -/
theorem determinantCovariantDerivative_contMDiff
    (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
    (q : ι → ∀ x : M, MetricTangentCoframe g x) (R : SpinCFrameRegularity4 A g q) :
    A.determinantCovariantDerivative.ContMDiffCovariantDerivative ∞ := by
  constructor
  constructor
  intro s hs
  rw [contMDiffOn_univ] at hs ⊢
  apply Spin4.BundleConnectionSmooth4.contMDiff_coreChartCovariantDerivative
    C.determinantRealCore A.determinantOperatorForm A.determinantOperatorForm_overlap
    g q R.frame_smooth ?_ (by simpa using hs)
  intro i a
  exact (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ)).contDiff.contMDiff.comp_contMDiffOn
    (R.determinant_smooth i a)

end IndexTheory.Index.DeterminantCurvatureVariation4
