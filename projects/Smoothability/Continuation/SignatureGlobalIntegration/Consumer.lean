import Continuation.SignatureGlobalIntegration.All

/-! Reversal of the original integral orientation reverses the geometric de Rham signature. -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.DifferentialForm DifferentialGeometry.Topology
open IndexTheory IndexTheory.DeRham IndexTheory.Donaldson Smoothability
open IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
open scoped Manifold ContDiff
local notation "I₄" => 𝓘(ℝ, Model4)
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [IsManifold I₄ ∞ M]

example : Function.Surjective (deRhamHom (I := I₄) (M := M) 4) := (deRhamTheorem I₄ 4).surjective

example [SimplyConnectedSpace M] (g : SmoothRiemannianMetric I₄ M)
    (o : ManifoldOrientation I₄ M 4) :
    let Q := LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)
    let Q' := LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o.opposite)
    (sigPos Q' : ℤ) - sigNeg Q' = -((sigPos Q : ℤ) - sigNeg Q) := by
  dsimp only
  rw [← intersectionSignature_eq_deRhamTwoFormPairing_inertia g o.opposite,
    ← intersectionSignature_eq_deRhamTwoFormPairing_inertia g o]
  have h := intersectionSignature_neg (tangentOrientedIntegralClass o)
    (tangentOrientedIntegralClass_isFundamental o)
  simpa only [tangentOrientedIntegralClass_opposite] using! h
