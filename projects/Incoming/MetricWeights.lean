/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted evaluation of Hermitian metrics at complex points.
-/
import FiberWeights
import SchemePointCoverTopology

/-! # The weights of a metric at complex points over the fixed base -/

noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.AffineComplexCoordinates
namespace MMPCheck.Projective

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] {κ : Type*}

/-- A total representative for the local weights. Only the values on
the respective patches at complex points over the base occur. -/
def metricWeights (s : X ⟶ Sℂ) (v : X → ℤ) (d : κ → X.functionField)
    (h : ∀ q : OverPoint s, CartierNorm v q.val) (j : κ) (q : Sℂ ⟶ X) : ℝ := by
  classical
  exact if hq : q ≫ s = 𝟙 _ then cartierNormValue (h ⟨q, hq⟩) (d j) else 0

/-- At every complex point of each patch this is the value on the
generator of the complex fiber. -/
theorem metric_weights_eq (s : X ⟶ Sℂ) (v : X → ℤ) (U : κ → X.Opens)
    (d : κ → X.functionField) (h : ∀ q : OverPoint s, CartierNorm v q.val) :
    FrameSquares v (Subtype.val : OverPoint s → _) U d (metricWeights s v d h) h := by
  intro j q _
  unfold metricWeights
  rw [dite_eq_left q.property]

end MMPCheck.Projective
end
