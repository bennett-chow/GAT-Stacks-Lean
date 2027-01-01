import Continuation.SignatureSmoothCupComparison.FourClass
import Continuation.SignatureIntersectionInertia.Inertia

/-! The given integral intersection signature equals the actual smooth singular cup inertia. -/
noncomputable section
open DifferentialGeometry.Topology IndexTheory.Donaldson IndexTheory.DeRham
open IndexTheory.SpinCIndex
open scoped Manifold ContDiff
namespace Smoothability
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [IsManifold 𝓘(ℝ, Model4) ∞ M] [SimplyConnectedSpace M]

/-- The four-class in the smooth pairing is the unique lift of the real image of the same
original integral fundamental class. Reversing the original class also reverses the pairing. -/
theorem intersectionSignature_eq_smoothCupPairing_inertia
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u) :
    let μ := IntegralRealHomology.coefficientHomology 4 u
    let v := (smoothToSingularHomologyEquiv 𝓘(ℝ, Model4) (M := M) 4).symm μ
    let Q := LinearMap.BilinMap.toQuadraticMap (cupPairing v)
    intersectionSignature u hu = (sigPos Q : ℤ) - sigNeg Q := by
  let μ := IntegralRealHomology.coefficientHomology 4 u
  let e := singularToSmoothCupIsometry 𝓘(ℝ, Model4) μ
  let v := (smoothToSingularHomologyEquiv 𝓘(ℝ, Model4) (M := M) 4).symm μ
  have he : (LinearMap.BilinMap.toQuadraticMap (singularCupPairing μ)).Equivalent
      (LinearMap.BilinMap.toQuadraticMap (cupPairing v)) := ⟨e.toQuadraticMap⟩
  dsimp only
  rw [intersectionSignature_eq_singularCupPairing_inertia u hu]
  exact congrArg₂ (fun a b : ℕ => (a : ℤ) - b) he.sigPos_eq he.sigNeg_eq

end Smoothability
