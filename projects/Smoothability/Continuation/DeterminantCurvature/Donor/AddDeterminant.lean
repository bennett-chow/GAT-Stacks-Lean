import Continuation.SpinCCompatibility.Donor.FrameRegularity4

/-! Exact donor determinant perturbation slice; see Difference/provenance.json. -/

noncomputable section
namespace IndexTheory.Index.Spin4
open Bundle Set
open scoped Manifold ContDiff Topology

section Coefficients
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}

namespace SpinCConnectionForms4

/-- Add an actual global imaginary covector to the determinant coefficients.
The tangent coefficients and the original cocycle are unchanged. -/
def addDeterminant (A : SpinCConnectionForms4 C)
    (a : ∀ x : M, TangentSpace I x →L[ℝ] ℂ)
    (ha : ∀ x X, star (a x X) = -a x X) : SpinCConnectionForms4 C where
  tangentForm := A.tangentForm
  determinantForm i x := A.determinantForm i x + a x
  tangent_skew := A.tangent_skew
  determinant_imaginary := by
    intro i x hx X
    simp only [add_apply, star_add, A.determinant_imaginary i x hx X,
      ha x X, neg_add_rev]
    abel
  tangent_overlap := A.tangent_overlap
  determinant_overlap := by
    intro i j x hx X
    simp only [add_apply, A.determinant_overlap i j x hx X]
    abel

variable (A : SpinCConnectionForms4 C)
  (a : ∀ x : M, TangentSpace I x →L[ℝ] ℂ)
  (ha : ∀ x X, star (a x X) = -a x X)

@[simp] theorem addDeterminant_tangentForm (i : ι) (x : M) :
    (A.addDeterminant a ha).tangentForm i x = A.tangentForm i x := rfl

@[simp] theorem addDeterminant_determinantForm (i : ι) (x : M) :
    (A.addDeterminant a ha).determinantForm i x = A.determinantForm i x + a x := rfl
end SpinCConnectionForms4
end Coefficients

section Normalized
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : DifferentialGeometry.SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)

namespace SpinCFrameRegularity4

/-- Smoothness of the actual frame components is preserved by a smooth
global determinant perturbation. Output smoothness is then a consequence of
the existing global Dirac producer, not a new input field. -/
theorem addDeterminant (R : SpinCFrameRegularity4 A g q)
    (a : ∀ x : M, TangentSpace I x →L[ℝ] ℂ)
    (ha : ∀ x X, star (a x X) = -a x X)
    (haSmooth : ∀ (i : ι) (j : Fin 4),
      ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun x =>
        a x (((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1)))
          (C.baseSet i)) :
    SpinCFrameRegularity4 (A.addDeterminant a ha) g q where
  frame_smooth := R.frame_smooth
  tangent_smooth := R.tangent_smooth
  determinant_smooth i j := (R.determinant_smooth i j).add (haSmooth i j)

end SpinCFrameRegularity4

end Normalized

end IndexTheory.Index.Spin4
end
