/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.BadRowLimitSingularFreeCover
import RicciFlow.Bamler.Structure.BadRowLimitParabolicMass
import RicciFlow.Bamler.Structure.BadRowSingularNull
import RicciFlow.Bamler.Structure.BadRowLimitSingularCover
import RicciFlow.Bamler.Structure.CanonicalOriginalRadiusSourceCoverAtlas
import RicciFlow.Bamler.Structure.CanonicalSplittingRegularity

/-! # Transport of the original-sequence radius cover atlas to bad-row slab limits

Bamler III, arXiv:2009.03243v2, `Prop_cover_sublevel_tdrrm` (TeX line 4931) at `Δ = 1`
(line 5893). The selected radius cover atlas
`CanonicalSplittingRegularity.exists_canonical_original_radius_source_cover_atlas` is proved
for original sequences of closed Ricci flows modelled on `𝓡 n`, with limit pair
`ofConjugateHeatFlowSupport` and pole at a common terminal time `T`. A bad-row slab limit
`IsBadRowSlabLimit X φ R C` has rows modelled on a general `E`, time-shifted to the pole `0`,
and the correspondence `varyingFamily (slabPair) R`.

`OriginalToBadRowTransportStatement E n` is the frozen transport step (owner: Lane B, with
its model-change infrastructure): the proved atlas at `Δ = 1` gives the sublevel-radius cover
child on every bad-row slab limit. Its expected components are the `E → ℝⁿ` model change of
the rows (metric, Levi-Civita connection, Ricci flow, heat and conjugate heat equations), the
time shift `T ↦ 0`, the identification of the slab correspondence with the reindexed source
correspondence, and the identification of the complement of the atlas's `smoothSet` with
`R.flow.singularPart` below the top. The file closes the sublevel-radius cover child, and the
whole limit `ν(𝒮) = 0` child, over it.
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Frozen transport step (Lane B).** The proved original-sequence radius cover atlas at
`Δ = 1` implies the sublevel-radius cover child on every bad-row slab limit in dimension
`n`. See the module docstring for the expected components. -/
def OriginalToBadRowTransportStatement (n : ℕ) [NeZero n] : Prop :=
  CanonicalOriginalRadiusSourceCoverAtlas.{u, u} n 1 → BadRowLimitSublevelRadiusCoverGen.{u} E n

/-- The sublevel-radius cover child over the transport step. -/
theorem badRowLimitSublevelRadiusCoverGen_of_transport {n : ℕ} [NeZero n]
    (hT : OriginalToBadRowTransportStatement.{u} E n) :
    BadRowLimitSublevelRadiusCoverGen.{u} E n :=
  hT ((canonicalSplittingRegularity_one.{u} n).exists_canonical_original_radius_source_cover_atlas
    (by norm_num))

/-- **The limit `ν(𝒮) = 0` child over the transport step.** -/
theorem codimTwoLimitSingularNullGen_of_transport {n : ℕ} [NeZero n]
    (hT : OriginalToBadRowTransportStatement.{u} E n) :
    CodimTwoLimitSingularNullGen.{u} E n :=
  codimTwoLimitSingularNullGen_of_children (badRowLimitParabolicMassGen n)
    (badRowLimitSingularCoverGen_of_children (badRowLimitSingularFreeCoverGen_of_children
      (badRowLimitSublevelRadiusCoverGen_of_transport hT)))

end RicciFlow.Bamler.Structure
