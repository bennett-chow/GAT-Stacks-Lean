/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.HKCorPSubPvarBProof
import RicciFlow.Bamler.Structure.Thm1560RowPStarRadiusProof
import RicciFlow.Bamler.Structure.Thm1560BallFloorProof
import RicciFlow.Bamler.Structure.Thm1560FrequentStarProof

/-! # Theorem 15.60: the slab radius ball floor, frequent star and continuity, closed

Bamler III, arXiv:2009.03243v2, proof of `Lem_tdrrm` (l.4743, l.4848–4859). The chain
`hkCorPSubPvarB` (HK Cor_P_sub_Pvar(b)) → `thm1560RowPStarRadius_of_corPSubPvarB` →
`thm1560SlabRadiusBallFloor_of_rowPStar` → `…_of_ballFloor` discharges every child: the
ball floor, the frequent-star child, zero continuity and continuity of the slab radius hold
outright.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The slab radius ball floor, unconditionally.** -/
theorem thm1560SlabRadiusBallFloor : Thm1560SlabRadiusBallFloorStatement.{u} E :=
  thm1560SlabRadiusBallFloor_of_rowPStar
    (thm1560RowPStarRadius_of_corPSubPvarB (hkCorPSubPvarB (E := E)))

/-- **The frequent-star child, unconditionally.** -/
theorem thm1560SlabRadiusFrequentStar : Thm1560SlabRadiusFrequentStarStatement.{u} E :=
  thm1560SlabRadiusFrequentStar_of_ballFloor thm1560SlabRadiusBallFloor

/-- **Zero continuity of the slab radius, unconditionally.** -/
theorem thm1560SlabRadiusZeroContinuity : Thm1560SlabRadiusZeroContinuityStatement.{u} E :=
  thm1560SlabRadiusZeroContinuity_of_ballFloor thm1560SlabRadiusBallFloor

/-- **Continuity of the slab radius, unconditionally.** -/
theorem thm1560SlabRadiusContinuous : Thm1560SlabRadiusContinuousStatement.{u} E :=
  thm1560SlabRadiusContinuous_of_ballFloor thm1560SlabRadiusBallFloor

end RicciFlow.Bamler.Structure
