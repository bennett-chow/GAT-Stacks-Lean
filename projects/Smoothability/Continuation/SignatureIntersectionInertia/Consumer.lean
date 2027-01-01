import Continuation.SignatureIntersectionInertia.All

/-! The ordinary real cup signature changes sign on reversal of the original fundamental class. -/
noncomputable section
open DifferentialGeometry.Topology IndexTheory.Donaldson IndexTheory.DeRham IndexTheory.SpinCIndex
open Smoothability

example {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace Model4 M]
    [SimplyConnectedSpace M] (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u) :
    let Q := fun v : integralSingularHomology 4 M => LinearMap.BilinMap.toQuadraticMap
      (singularCupPairing (IntegralRealHomology.coefficientHomology 4 v))
    (sigPos (Q (-u)) : ℤ) - sigNeg (Q (-u)) = -((sigPos (Q u) : ℤ) - sigNeg (Q u)) := by
  dsimp only
  exact (intersectionSignature_eq_singularCupPairing_inertia (-u)
    (isFundamentalClass4_neg u hu)).symm.trans ((intersectionSignature_neg u hu).trans
      (congrArg Neg.neg (intersectionSignature_eq_singularCupPairing_inertia u hu)))
