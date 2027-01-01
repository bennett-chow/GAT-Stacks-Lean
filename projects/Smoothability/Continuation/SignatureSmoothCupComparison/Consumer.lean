import Continuation.SignatureSmoothCupComparison.All

/-! The smooth real cup signature changes sign on reversal of the original fundamental class. -/
noncomputable section
open DifferentialGeometry.Topology IndexTheory.Donaldson IndexTheory.DeRham IndexTheory.SpinCIndex
open Smoothability
open scoped Manifold ContDiff

example {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace Model4 M]
    [IsManifold 𝓘(ℝ, Model4) ∞ M] [SimplyConnectedSpace M]
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u) :
    let Q := fun v : integralSingularHomology 4 M => LinearMap.BilinMap.toQuadraticMap
      (cupPairing ((smoothToSingularHomologyEquiv 𝓘(ℝ, Model4) (M := M) 4).symm
        (IntegralRealHomology.coefficientHomology 4 v)))
    (sigPos (Q (-u)) : ℤ) - sigNeg (Q (-u)) = -((sigPos (Q u) : ℤ) - sigNeg (Q u)) := by
  dsimp only
  exact (intersectionSignature_eq_smoothCupPairing_inertia (-u)
    (isFundamentalClass4_neg u hu)).symm.trans ((intersectionSignature_neg u hu).trans
      (congrArg Neg.neg (intersectionSignature_eq_smoothCupPairing_inertia u hu)))
