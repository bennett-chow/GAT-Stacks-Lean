import RicciFlow.Bamler.Structure.ConeLimitUnitLink

/-! Axiom audit (Claude C): `RowUnitLinkStatement` proved outright as `rowUnitLink`,
by a connectedness argument for the submersion `(q, y)` on `{q > 0}`. -/

universe u uE

open RicciFlow.Bamler.Structure in
/-- The proof has exactly the frozen target type, with no children. -/
example {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} : RowUnitLinkStatement.{u} E k :=
  rowUnitLink

#print axioms RicciFlow.Bamler.Structure.rowUnitLink
#print axioms RicciFlow.Bamler.Structure.SplitStaticLimit.mfderiv_radialCoordinateMap_surjective
#print axioms RicciFlow.Bamler.Structure.SplitStaticLimit.exists_radialPotential_pos
#print axioms RicciFlow.Bamler.Structure.SplitStaticLimit.closure_image_inter_subset
#print RicciFlow.Bamler.Structure.RowUnitLinkStatement
