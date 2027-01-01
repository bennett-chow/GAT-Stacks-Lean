import Continuation.SignatureHarmonicSurjectivity.Surjective
import Continuation.SignatureHarmonicClasses.Inertia
import Continuation.SignatureGlobalIntegration.Inertia

/-! The original tangent-oriented intersection signature as the trace on smooth harmonic forms. -/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm Module.End
open IndexTheory IndexTheory.Donaldson IndexTheory.SpinCIndex
open IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
open scoped Manifold ContDiff

namespace IndexTheory
variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

/-- The original harmonic-class equivalence preserves the wedge-integral pairing on all of
de Rham cohomology in degree two. -/
def harmonicTwoFormDeRhamIsometry (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    LinearMap.BilinForm.IsometryEquiv
      ((deRhamTwoFormPairing g o).compl₁₂
        (harmonicTwoFormToDeRham g o) (harmonicTwoFormToDeRham g o))
      (deRhamTwoFormPairing g o) where
  toLinearEquiv := harmonicTwoFormDeRhamEquiv g o
  map_app' := fun _ _ => rfl

/-- The full de Rham pairing has positive and negative indices equal to the dimensions of the
self-dual and anti-self-dual smooth harmonic two-forms. -/
theorem deRhamTwoFormPairing_harmonic_inertia (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    let Q := LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)
    let S := (metricHodgeStarHarmonicTwoForm g o).toLinearMap
    And (sigPos Q = Module.finrank ℝ (eigenspace S 1))
      (sigNeg Q = Module.finrank ℝ (eigenspace S (-1))) := by
  let e := (harmonicTwoFormDeRhamIsometry g o).toQuadraticMap
  have he : (LinearMap.BilinMap.toQuadraticMap
      ((deRhamTwoFormPairing g o).compl₁₂
        (harmonicTwoFormToDeRham g o) (harmonicTwoFormToDeRham g o))).Equivalent
        (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) := ⟨e⟩
  exact ⟨he.sigPos_eq.symm.trans (harmonicTwoFormPairing_sigPos g o),
    he.sigNeg_eq.symm.trans (harmonicTwoFormPairing_sigNeg g o)⟩

/-- The inertia difference of the full de Rham pairing equals the trace of the original
Hodge star on the differential harmonic kernel. -/
theorem deRhamTwoFormPairing_signature_eq_harmonic_trace (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    let Q := LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)
    (sigPos Q : ℝ) - sigNeg Q =
      LinearMap.trace ℝ (metricHodgeLaplacianTwoForm g o).ker
        (metricHodgeStarHarmonicTwoForm g o).toLinearMap := by
  dsimp only
  obtain ⟨hp, hn⟩ := deRhamTwoFormPairing_harmonic_inertia g o
  have h := harmonicTwoFormPairing_signature_eq_trace g o
  rw [harmonicTwoFormPairing_sigPos, harmonicTwoFormPairing_sigNeg] at h
  simpa only [hp, hn] using h

end IndexTheory

namespace Smoothability
local notation "I₄" => 𝓘(ℝ, Model4)
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [IsManifold I₄ ∞ M] [SimplyConnectedSpace M]

/-- The genuine integral intersection signature of the tangent-oriented fundamental class,
viewed over the reals, is the trace of the Hodge star on the smooth harmonic two-forms. -/
theorem intersectionSignature_eq_harmonicHodgeStar_trace
    (g : SmoothRiemannianMetric I₄ M) (o : ManifoldOrientation I₄ M 4) :
    (intersectionSignature (tangentOrientedIntegralClass o)
      (tangentOrientedIntegralClass_isFundamental o) : ℝ) =
      LinearMap.trace ℝ (metricHodgeLaplacianTwoForm g o).ker
        (metricHodgeStarHarmonicTwoForm g o).toLinearMap := by
  let Q := LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)
  calc
    _ = (((sigPos Q : ℤ) - sigNeg Q : ℤ) : ℝ) :=
      congrArg (fun n : ℤ => (n : ℝ)) (intersectionSignature_eq_deRhamTwoFormPairing_inertia g o)
    _ = (sigPos Q : ℝ) - sigNeg Q := by norm_cast
    _ = _ := deRhamTwoFormPairing_signature_eq_harmonic_trace g o

end Smoothability
