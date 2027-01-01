import Continuation.SignatureOrientationDerivative.All

/-! Every negative-determinant linear coordinate change reverses any top local integral class. -/
noncomputable section
open DifferentialGeometry.Topology Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

example (A : E ≃L[ℝ] E) (hA : LinearMap.det A.toLinearMap < 0)
    (z : integralLocalHomology (Module.finrank ℝ E) (0 : E)) :
    integralRelativeHomologyMap (Module.finrank ℝ E) (ContinuousMap.ofClass A)
      (show MapsTo A ({0}ᶜ : Set E) ({0}ᶜ : Set E) from
        fun _ hx h => hx (A.injective (h.trans (map_zero A).symm))) z = -z := by
  rw [integralRelativeHomologyMap_linearEquiv_eq_det_sign A, sign_neg hA]
  simp
