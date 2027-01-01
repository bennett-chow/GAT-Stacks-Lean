/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LaneCFrontierAssemblyShift
import RicciFlow.Bamler.Structure.Box27AddClosed
import RicciFlow.Bamler.Structure.Box211NullClosed
import RicciFlow.Bamler.Structure.BoxThm25PerLimit
import RicciFlow.Bamler.Structure.BoxThm24b
import RicciFlow.Bamler.Structure.Cor172Chain
import RicciFlow.Bamler.Structure.Prop171FourFrontierV13

/-! # ConeALE boxes #2, #3, #4, #6 and #8 over Assumption 15.6 at `Δ = 3`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`. Assembly glue only; no new mathematics.

The proof of `noncollapsedRFLimitSubseqStarCoverUnif_of_children` reads its working-assumption
binder `CanonicalSplittingRegularityFourStatement` only through
`CanonicalSplittingRegularity n 3` (`mono_delta`, Assumption 15.6 at `Δ = 3`, the input of
`Prop_cover_sublevel_tdrrm` at `Δ = 3`, l.4931–4945). Its other two binders are proved:
`noncollapsedRFLimitTdrrm` (`Lem_tdrrm`, l.4741) and the sublevel cover over the proved
room-pole cover. So the uniform subsequence cover of `𝒮*(κ)`, the null condition
`Box210NullEveryStatement` (through the existing StarCover chain), and the boxes

* #2 Addendum 2.7 (`bamStruct_add_2_7_of_null`),
* #3 Theorem 2.10 (`bamStruct_thm_2_10_of_null`),
* #4 Theorem 2.11 (`bamStruct_thm_2_11_of_null`),
* #6 Theorem 2.5 (`regularPart_isSmoothAt_of_perLimit`, without the null condition),
* #8 Theorem 2.4(b) (`bamStruct_thm_2_4b_of_children` with the singular cover from the
  uniform cover)

rest on the single hypothesis `∀ n [NeZero n], CanonicalSplittingRegularity n 3`.

At `n = 4` that hypothesis follows from Proposition 17.1 (`Prop_reg_codim_4`, l.5984) through
Corollary 17.2 (`cor172Gen_of_prop171Gen`, `Δ = 4`) and `mono_delta` (`Δ = 3`); with
`prop171Gen_four_of_twoLeaves` (V13) it rests on `hprod` and `hDevWA`.
-/

set_option autoImplicit false

universe u

namespace RicciFlow.Bamler.Structure

/-! ## The uniform cover and the null condition -/

/-- **`SubseqStarCoverUnif` over Assumption 15.6 at `Δ = 3` in every dimension.** The proof of
`noncollapsedRFLimitSubseqStarCoverUnif_of_children`, with `Lem_tdrrm` and the sublevel cover
discharged by the proved `noncollapsedRFLimitTdrrm` and
`noncollapsedRFLimitSublevelCover_of_roomPole noncollapsedRFLimitRoomPoleCover`. -/
theorem noncollapsedRFLimitSubseqStarCoverUnif_of_csrThree
    (hcsr : ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{0} n 3) :
    NoncollapsedRFLimitSubseqStarCoverUnifStatement := by
  intro n _ Y₀ τ₀ Tinf L hS hIn
  obtain ⟨κ, hκ, rad, hrad, hzero⟩ := noncollapsedRFLimitTdrrm L hS hIn
  have hn : 1 ≤ n := NeZero.one_le
  refine ⟨κ, hκ, fun t => ?_⟩
  exact setSliceCoverAt_of_radiusSublevelCover L.flow L.ordConnected _ rad hzero t
    (η := 1 / 2) (by norm_num) (by norm_num)
    (noncollapsedRFLimitSublevelCover_of_roomPole noncollapsedRFLimitRoomPoleCover L 3 (hcsr n)
      le_rfl (by omega) κ hκ rad hrad t)

/-- **`ν_{x;s}(𝒮*_s) = 0` (`Box210NullEveryStatement`) over Assumption 15.6 at `Δ = 3`**, through
the existing chain: StarCover from SubseqStarCover and SubseqSmoothSubset (per-limit, with the
proved pole mass, row Nash identity, Theorem 15.45(a) and per-limit small-scale Nash entropy). -/
theorem box210NullEvery_of_csrThree
    (hcsr : ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{0} n 3) :
    Box210NullEveryStatement :=
  box210NullEvery_of_children (noncollapsedRFLimitPoleMass_of_nash noncollapsedRFLimitRowNash)
    (noncollapsedRFLimitStarCover_of_children
      (noncollapsedRFLimitSubseqStarCover_of_unif
        (noncollapsedRFLimitSubseqStarCoverUnif_of_csrThree hcsr))
      (noncollapsedRFLimitSubseqSmoothSubset_of_perLimit
        (noncollapsedRFLimitSubseqStarCoverUnif_of_csrThree hcsr)
        (noncollapsedRFLimitPoleMass_of_nash noncollapsedRFLimitRowNash) box210RowNash
        box210IntrinsicConvergence limitNashSmallScaleRegularAt))

/-! ## The boxes -/

/-- **Box #2, Bamler III Addendum 2.7**, over Assumption 15.6 at `Δ = 3`. -/
theorem bamStruct_add_2_7_of_csrThree
    (hcsr : ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{0} n 3) :
    BamStructBoxes.bamStruct_add_2_7_Statement :=
  bamStruct_add_2_7_of_null (box210NullEvery_of_csrThree hcsr)

/-- **Box #3, Bamler III Theorem 2.10**, over Assumption 15.6 at `Δ = 3`. -/
theorem bamStruct_thm_2_10_of_csrThree
    (hcsr : ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{0} n 3) :
    BamStructBoxes.bamStruct_thm_2_10_Statement :=
  bamStruct_thm_2_10_of_null (box210NullEvery_of_csrThree hcsr)

/-- **Box #4, Bamler III Theorem 2.11**, over Assumption 15.6 at `Δ = 3`. -/
theorem bamStruct_thm_2_11_of_csrThree
    (hcsr : ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{0} n 3) :
    BamStructBoxes.bamStruct_thm_2_11_Statement :=
  bamStruct_thm_2_11_of_null (box210NullEvery_of_csrThree hcsr)

/-- **Box #6, Bamler III Theorem 2.5 (`ℛ ⊆ ℛ*`)**, over Assumption 15.6 at `Δ = 3`, through the
per-limit route (the null condition is not used). -/
theorem bamStruct_thm_2_5_of_csrThree
    (hcsr : ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{0} n 3) :
    BamStructBoxes.bamStruct_thm_2_5_Statement :=
  regularPart_isSmoothAt_of_perLimit (noncollapsedRFLimitSubseqStarCoverUnif_of_csrThree hcsr)
    (noncollapsedRFLimitPoleMass_of_nash noncollapsedRFLimitRowNash) box210RowNash
    box210IntrinsicConvergence limitNashSmallScaleRegularAt

/-- **Box #8, Bamler III Theorem 2.4(b)**, over Assumption 15.6 at `Δ = 3`. -/
theorem bamStruct_thm_2_4b_of_csrThree
    (hcsr : ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{0} n 3) :
    BamStructBoxes.bamStruct_thm_2_4b_Statement :=
  bamStruct_thm_2_4b_of_children (noncollapsedRFLimitPoleMass_of_nash noncollapsedRFLimitRowNash)
    (noncollapsedRFLimitSingularCover_of_subseqStarCoverUnif
      (noncollapsedRFLimitSubseqStarCoverUnif_of_csrThree hcsr))

/-! ## Assumption 15.6 at `Δ = 3` in dimension four -/

/-- **Assumption 15.6 at `(n, Δ) = (4, 3)` from Proposition 17.1 at `n = 4`**: Corollary 17.2
(`Δ = 4`) and monotonicity in `Δ`. -/
theorem canonicalSplittingRegularity_four_three_of_prop171Gen
    (h : Prop171StatementGen.{u} 4) : CanonicalSplittingRegularity.{u} 4 3 :=
  (cor172Gen_of_prop171Gen h).mono_delta (by norm_num)

/-- **Assumption 15.6 at `(n, Δ) = (4, 3)` over the two V13 leaves** `hprod` and `hDevWA`
(`prop171Gen_four_of_twoLeaves`). -/
theorem canonicalSplittingRegularity_four_three_of_twoLeaves
    (hprod : CentredLimitFlatProductComponentStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hDevWA : WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin 4))) :
    CanonicalSplittingRegularity.{0} 4 3 :=
  canonicalSplittingRegularity_four_three_of_prop171Gen (prop171Gen_four_of_twoLeaves hprod hDevWA)

end RicciFlow.Bamler.Structure
