import Continuation.DeterminantCurvature.Donor.ConnectionSmoothCore
import Continuation.SpinCCompatibility.FrameRegularity
import Continuation.SpinCCompatibility.Donor.SpinCConnectionDescent
import Continuation.SpinCCompatibility.Donor.NativeSmoothRegularity

/-! # Smooth covariant derivatives on the original chiral bundles

The original chiral connections carry smooth sections to smooth cotangent Hom
sections and satisfy the standard smooth covariant-derivative class.
-/

namespace IndexTheory.Index.Spin4.BundleConnectionSmooth4
noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology

section Chiral
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : DifferentialGeometry.SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x) (R : SpinCFrameRegularity4 A g q)

private instance positiveRealFiberTopologicalAddGroup :
    ∀ x, IsTopologicalAddGroup (C.positiveRealCore.Fiber x) :=
  fun _ => inferInstanceAs (IsTopologicalAddGroup positiveSpinors)

private instance negativeRealFiberTopologicalAddGroup :
    ∀ x, IsTopologicalAddGroup (C.negativeRealCore.Fiber x) :=
  fun _ => inferInstanceAs (IsTopologicalAddGroup negativeSpinors)

private instance positiveRealFiberContinuousSMul :
    ∀ x, ContinuousSMul ℝ (C.positiveRealCore.Fiber x) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ positiveSpinors)

private instance negativeRealFiberContinuousSMul :
    ∀ x, ContinuousSMul ℝ (C.negativeRealCore.Fiber x) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ negativeSpinors)

include R

/-- Smooth positive sections have smooth covariant derivatives in the actual
cotangent Hom bundle of the original positive chiral bundle. -/
theorem contMDiff_positiveCovariantDerivative
    {s : ∀ x, C.positiveCore.Fiber x}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun y => (⟨y, s y⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber))) :
    ContMDiff I (I.prod 𝓘(ℝ, E4 →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, A.positiveCovariantDerivative s y⟩ : TotalSpace (E4 →L[ℝ] positiveSpinors)
        (fun y => TangentSpace I y →L[ℝ] C.positiveCore.Fiber y))) :=
  contMDiff_coreChartCovariantDerivative C.positiveRealCore A.positiveForm
    A.positiveForm_overlap g q R.frame_smooth R.positiveForm_smooth hs

/-- The same actual Hom-valued regularity for negative chiral sections. -/
theorem contMDiff_negativeCovariantDerivative
    {s : ∀ x, C.negativeCore.Fiber x}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun y => (⟨y, s y⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber))) :
    ContMDiff I (I.prod 𝓘(ℝ, E4 →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, A.negativeCovariantDerivative s y⟩ : TotalSpace (E4 →L[ℝ] negativeSpinors)
        (fun y => TangentSpace I y →L[ℝ] C.negativeCore.Fiber y))) :=
  contMDiff_coreChartCovariantDerivative C.negativeRealCore A.negativeForm
    A.negativeForm_overlap g q R.frame_smooth R.negativeForm_smooth hs

/-- The positive connection satisfies the standard smooth connection class;
this is stronger than regularity of four chosen evaluations or of Dirac. -/
theorem positiveCovariantDerivative_contMDiff :
    A.positiveCovariantDerivative.ContMDiffCovariantDerivative ∞ := by
  constructor
  constructor
  intro s hs
  rw [contMDiffOn_univ] at hs ⊢
  exact contMDiff_positiveCovariantDerivative A g q R (by simpa using hs)

theorem negativeCovariantDerivative_contMDiff :
    A.negativeCovariantDerivative.ContMDiffCovariantDerivative ∞ := by
  constructor
  constructor
  intro s hs
  rw [contMDiffOn_univ] at hs ⊢
  exact contMDiff_negativeCovariantDerivative A g q R (by simpa using hs)

end Chiral

end
end IndexTheory.Index.Spin4.BundleConnectionSmooth4
