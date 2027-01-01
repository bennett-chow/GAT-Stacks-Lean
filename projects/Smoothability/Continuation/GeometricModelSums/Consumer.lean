import Continuation.GeometricModelSums.All

/-! The two-plane indefinite example uses exactly the two oppositely oriented original planes. -/
noncomputable section
open DifferentialGeometry.Topology IndexTheory.Donaldson LinearMap.BilinForm
open Smoothability.Realization Smoothability.Realization.OrientedFourModel

example : signedProjectiveSum 1 1 = sum (projective 1 isUnit_one)
    (projective (-1) isUnit_neg_one) ∧
    Nonempty ((intersectionForm (signedProjectiveSum 1 1).fundamental).IsometryEquiv
      (integralSignedDiagonal 1 1)) := by
  refine ⟨?_, signedProjectiveSum_intersection_form 1 1⟩
  rfl

example : (projectiveSum 0 Fin.elim0 (fun i => Fin.elim0 i)).carrier = Sphere4 := rfl
