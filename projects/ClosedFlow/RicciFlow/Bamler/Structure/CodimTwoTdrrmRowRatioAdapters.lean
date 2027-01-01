/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowSplitProof
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioEntropy
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioStaticSplit
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioTransport
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioRadialMass
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioCentreProof
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioRadialIntegrable
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioLocalLowerProof
import RicciFlow.Bamler.Structure.LimitRowAlongRouteClosed
import RicciFlow.Bamler.Structure.CodimTwoBadRowRegularScaleProved

/-! # The row children at `-a` as special cases of the RowRadiusRatio′ children at `-s`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the Claim `eq_tdrrm_q_bound`.

The row children of `CodimTwoTdrrmRowRadiusProof.lean` and `CodimTwoTdrrmRowSplitProof.lean`
fix the slice time `-a`, `a ∈ (1, 2)`; the proved RowRadiusRatio′ children hold at every slice
time `-s`, `s > 0`, with the constants (`Y'`, `β`) chosen before the rows. They are read here at
`s := a` (`0 < 1 < a`), and the radial mass child at the pole scale `r = 1`. No new mathematics.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The entropy floor at the chart points, proved** (`codimTwoTdrrmRatioEntropyFloor` at
`s := a`). -/
theorem codimTwoTdrrmRowEntropyFloor_ofRatio {n : ℕ} :
    CodimTwoTdrrmRowEntropyFloorStatementGen.{u} E n := by
  intro _ hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC a ha σ hσ L hpt χ hχ yinf q hy hq
  obtain ⟨Y', hY'⟩ := codimTwoTdrrmRatioEntropyFloor (E := E) hdim Y
  exact ⟨Y', hY' X y δ htol hδ hsplitY hst hss φ R C hRC a (zero_lt_one.trans ha.1) σ hσ L
    hpt χ hχ yinf q hy hq⟩

/-- **Propagation of staticity to the chart points, proved** (`codimTwoTdrrmRatioStatic` at
`s := a`). -/
theorem codimTwoTdrrmRowStatic_ofRatio {n : ℕ} :
    CodimTwoTdrrmRowStaticStatementGen.{u} E n := by
  intro _ hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC a ha σ hσ L hpt χ hχ yinf q hy hq
    ε hε
  obtain ⟨β, hβ, hS⟩ := codimTwoTdrrmRatioStatic (E := E) hdim Y ε hε
  exact ⟨β, hβ, hS X y δ htol hδ hsplitY hst hss φ R C hRC a (zero_lt_one.trans ha.1) σ hσ L
    hpt χ hχ yinf q hy hq⟩

/-- **`Lem_nu_Pstar_bound` at the chart points, proved** (`codimTwoTdrrmRatioTransport` at
`s := a`). -/
theorem codimTwoTdrrmRowTransport_ofRatio {n : ℕ} :
    CodimTwoTdrrmRowTransportStatementGen.{u} E n := by
  intro _ hdim Y X htol φ R C hRC a ha
  exact codimTwoTdrrmRatioTransport hdim Y X htol φ R C hRC a (zero_lt_one.trans ha.1)

/-- **The radial mass bound at pole scale `1`, proved** (the proved RowRadiusRatio′ radial mass
child at `s := a`, `r := 1`). -/
theorem codimTwoTdrrmRowRadialMass_ofRatio {n : ℕ} :
    CodimTwoTdrrmRowRadialMassStatementGen.{u} E n := by
  intro _ hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC a ha σ hσ L hpt χ hχ yinf q hy hq
    z hz
  exact codimTwoTdrrmRatioRadialMass_of_children
    (codimTwoTdrrmRatioKernelConcentration_of_centre codimTwoTdrrmRatioCentreProximity)
    codimTwoTdrrmRatioRadialLocalLower codimTwoTdrrmRatioRadialIntegrable hdim Y X y δ htol hδ
    hsplitY hst hss φ R C hRC a (zero_lt_one.trans ha.1) σ hσ L hpt χ hχ yinf q hy hq z hz 1
    one_pos

/-- **Splitting at the chart points over the large-scale child alone.** -/
theorem codimTwoTdrrmRowSplit_of_large {n : ℕ}
    (hlarge : CodimTwoTdrrmRowSplitLargeStatementGen.{u} E n) :
    CodimTwoTdrrmRowSplitStatementGen.{u} E n :=
  codimTwoTdrrmRowSplit_of_children codimTwoTdrrmRowTransport_ofRatio
    codimTwoTdrrmRowRadialMass_ofRatio hlarge

/-- **The regular slice cone data at an age, over the tail, the not-full child and the
large-scale splitting child** (compact capture is `regularPartCompactCapture`, proved). -/
theorem codimTwoRegularSliceConeDataAtAge_of_tailLargeNotFull {n : ℕ}
    (hconv : CodimTwoBadRowSliceConvergenceTailStatement.{u} E n)
    (hfull : CodimTwoBadRowSingularSliceNotFullStatement.{u} E n)
    (hlarge : CodimTwoTdrrmRowSplitLargeStatementGen.{u} E n) :
    CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} E n :=
  codimTwoRegularSliceConeDataAtAge_of_remaining hconv
    regularPartCompactCapture hfull
    codimTwoTdrrmRowEntropyFloor_ofRatio codimTwoTdrrmRowStatic_ofRatio
    (codimTwoTdrrmRowSplit_of_large hlarge)

end RicciFlow.Bamler.Structure
