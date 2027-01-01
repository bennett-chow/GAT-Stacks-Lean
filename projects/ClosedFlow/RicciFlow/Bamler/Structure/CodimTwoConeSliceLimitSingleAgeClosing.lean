/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeLinkVolumeAtAgeProof
import RicciFlow.Bamler.Structure.CodimTwoConeTightnessNullAgeProof
import RicciFlow.Bamler.Structure.CodimTwoConeAgeChartsCompressionProof
import RicciFlow.Bamler.Structure.CodimTwoBadRowSliceConvergenceTailProved
import RicciFlow.Bamler.Structure.CodimTwoConeRadialChartsNullAgeProof

/-! # `hConeLimG` at a single age over the radial charts alone

Three of the four single-age children are proved: the link volume, the chart compression and
the tightness (the latter over the slice tail, now proved hypothesis-free). So `hConeLimG`
rests only on `CodimTwoConeRadialChartsNullAgeStatementGen`, and through
`codimTwoConeRadialChartsNullAge_of_claim` only on the Claim `CodimTwoTdrrmQBoundStatementGen`. -/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Tightness at a null age, proved.** -/
theorem codimTwoConeTightnessNullAgeGen {n : ℕ} :
    CodimTwoConeTightnessNullAgeStatementGen.{u} E n :=
  codimTwoConeTightnessNullAge_of_slice codimTwoBadRowSliceConvergenceTail

/-- **`hConeLimG` at a single age over the radial charts at a null age alone.** -/
theorem codimTwoConeSliceLimitGen_of_radialNullAge {n : ℕ}
    (hRad : CodimTwoConeRadialChartsNullAgeStatementGen.{u} E n) :
    CodimTwoConeSliceLimitStatementGen.{u} E n :=
  codimTwoConeSliceLimitGen_of_singleAge hRad (codimTwoConeAgeChartsCompressionGen n)
    codimTwoConeTightnessNullAgeGen (codimTwoConeLinkVolumeAtAgeGen n)

/-- **`hConeLimG` at a single age over the Claim (`eq_tdrrm_q_bound`) alone.** -/
theorem codimTwoConeSliceLimitGen_of_claim {n : ℕ}
    (hClaim : CodimTwoTdrrmQBoundStatementGen.{u} E n) :
    CodimTwoConeSliceLimitStatementGen.{u} E n :=
  codimTwoConeSliceLimitGen_of_radialNullAge (codimTwoConeRadialChartsNullAge_of_claim hClaim)

end RicciFlow.Bamler.Structure
