/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPolePastLaplacianBoundGenSplit

/-! # Axiom check J104: child A2d-bound `CentredPolePastLaplacianBoundStatementGen`, split

`CentredPolePastLaplacianBoundGenSplit.lean`: the pole Laplacian bound over (L1) the cylinder
sup bound and (L2) the interior Hessian estimate, with (L3) the trace inequality proved.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.abs_sliceLaplacian_le_sqrt_finrank_mul_hessNorm
#print axioms RicciFlow.Bamler.Structure.centredPolePastLaplacianBoundGen_of_children

/-- The closure has exactly the frozen type of A2d-bound. -/
example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ)
    (hsup : RicciFlow.Bamler.Structure.CentredPoleCylinderSupBoundStatementGen.{0} E n)
    (hint : RicciFlow.Bamler.Structure.PoleInteriorHessianEstimateStatement.{0} E) :
    RicciFlow.Bamler.Structure.CentredPolePastLaplacianBoundStatementGen.{0} E n :=
  RicciFlow.Bamler.Structure.centredPolePastLaplacianBoundGen_of_children hsup hint
