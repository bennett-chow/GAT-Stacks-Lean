/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularStarGoodPiece
import RicciFlow.Bamler.Structure.LimitRowWindowSmoothSubseq
import RicciFlow.Bamler.Structure.LimitRowWindowSmoothRadius
import RicciFlow.Bamler.Structure.Thm1528WindowChildrenClosed

/-! # `ℛ ⊆ ℛ*` on limit rows from good subsequences

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Corollary `Cor_RRstar_RR` (l.5264):
"any subsequence has a further subsequence allowing `Lem_tdrrm`". For a slab limit `(φ, R, C)`
and a regular point `z` of a window, along every subsequence `ψ` the radius selection
(`thm1528RadiusSelection`) gives a further `ψ'` for which `φ ∘ (ψ ∘ ψ')` is good
(`IsLimitRowRadiusGood`); on a far tail of it `z` is in `ℛ*` by the per-sequence result
(`LimitRowRegularStarAtStatement`); the subsequence principle
(`LimitRowWindowSmoothSubseqStatement`) puts `z` in `ℛ*` of the original window.

* `thm1528SubseqCorrespondence_comp`: reindexing twice is reindexing along the composite.
* `limitRowRegularStar_of_at`: the composition, for any per-sequence input.
* `limitRowRegularStarPole_of_good_subseq`: `ℛ ⊆ ℛ*` for rows ending at their pole, over the
  primed lower bound and the subsequence principle; `limitRowRegularStarPole_of_lowerBound`
  with the subsequence principle discharged.
* `limitRowRegularStar_of_good_subseq`: `LimitRowRegularStarStatement E` over the same two and
  the child `LimitRowWindowStarSpaceTimeCoverGoodStatement E`;
  `limitRowRegularStar_of_lowerBound_cover` with the subsequence principle discharged.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Bamler.Entropy
open scoped Topology ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Reindexing preserves heterogeneous equality of correspondences over equal families. -/
theorem correspondence_reindex_heq_of_heq {A : Set ℝ} {I₁ I₂ : Option ℕ → Set ℝ}
    {P₁ : ∀ o, MetricFlowPair.{u} (I₁ o)} {P₂ : ∀ o, MetricFlowPair.{u} (I₂ o)}
    (hI : I₁ = I₂) (hP : HEq P₁ P₂)
    {C₁ : MetricFlow.Correspondence.{u, u} (fun o => (P₁ o).flow) A}
    {C₂ : MetricFlow.Correspondence.{u, u} (fun o => (P₂ o).flow) A} (hC : HEq C₁ C₂)
    (g : Option ℕ → Option ℕ) : HEq (C₁.reindex g) (C₂.reindex g) := by
  subst hI
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hC
  rfl

/-- Reindexing along equal maps gives heterogeneously equal correspondences. -/
theorem correspondence_reindex_heq_of_eq {A : Set ℝ} {I : Option ℕ → Set ℝ}
    {P : ∀ o, MetricFlowPair.{u} (I o)}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A)
    {f g : Option ℕ → Option ℕ} (h : f = g) : HEq (C.reindex f) (C.reindex g) := by
  subst h
  rfl

/-- **Reindexing twice is reindexing along the composite.** -/
theorem thm1528SubseqCorrespondence_comp [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (ψ ψ' : ℕ → ℕ) :
    thm1528SubseqCorrespondence Z (φ ∘ ψ) R (thm1528SubseqCorrespondence Z φ R C ψ) ψ' =
      thm1528SubseqCorrespondence Z φ R C (ψ ∘ ψ') := by
  apply eq_of_heq
  refine (thm1528SubseqCorrespondence_heq Z (φ ∘ ψ) R _ ψ').trans ?_
  refine HEq.trans (correspondence_reindex_heq_of_heq (thm1528_subseq_domains_eq Z φ ψ)
    (thm1528_subseq_family_heq Z φ ψ R) (thm1528SubseqCorrespondence_heq Z φ R C ψ)
    (Option.map ψ')) ?_
  refine HEq.trans ?_ (thm1528SubseqCorrespondence_heq Z φ R C (ψ ∘ ψ')).symm
  have h : (fun o => Option.map ψ (Option.map ψ' o)) = Option.map (ψ ∘ ψ') := by
    funext o
    cases o <;> rfl
  exact correspondence_reindex_heq_of_eq C h

/-- **`ℛ ⊆ ℛ*` on the windows of every slab limit of `Z`, from the per-sequence result on good
sequences** and the subsequence principle. -/
theorem limitRowRegularStar_of_at [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (hsub : LimitRowWindowSmoothSubseqStatement.{u} E)
    (hat : ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → IsLimitRowRadiusGood Z φ R C →
      LimitRowRegularStarAtStatement Z φ R C)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (hZ : IsLimitRowSlabLimit Z φ R C) (a : ℝ) (M : ℕ)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)) :
    (limitRowWindow Z φ R M a none).flow.regularPart ⊆
      smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0) hI hIn hcompat := by
  intro w hw
  have hsw : (((limitRowWindowToLimit w).time : ℝ)) ∈ Ioo a 0 := w.time.2.1.2
  have ha : a < 0 := hsw.1.trans hsw.2
  refine hsub Y Z hlim φ R C hZ a M hS hIn (limitRowWindowToLimit w) hsw fun ψ hψ => ?_
  have hZ1 := isLimitRowSlabLimit_subseq hZ hψ
  obtain ⟨ψ', hψ', rad, hrad⟩ := thm1528RadiusSelection Y Z hlim (φ ∘ ψ) R _ hZ1
  have hZ2 := isLimitRowSlabLimit_subseq hZ1 hψ'
  rw [thm1528SubseqCorrespondence_comp] at hZ2 hrad
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict hlim hZ2 a
  obtain ⟨hlt', hS'⟩ := hN N le_rfl
  have hIn' := fun o => limitRowWindow_nontrivial ha hlt' hS' o
  refine ⟨ψ', hψ', N, hS', hIn', ?_⟩
  exact hat (φ ∘ (ψ ∘ ψ')) R _ hZ2 ⟨rad, hrad⟩ a N hlt' hS' _ hIn' _ hw

variable (E) in
/-- **`Cor_RRstar_RR`, `ℛ ⊆ ℛ*`, for rows ending at their pole**: `LimitRowRegularStarStatement`
with the premise `IsGreatest (Z i).D.carrier (Z i).T` (the source's `I_i = (-T_i, 0]`). -/
def LimitRowRegularStarPoleStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    (∀ i, IsGreatest (Z i).D.carrier (Z i).T) →
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      (limitRowWindow Z φ R M a none).flow.regularPart ⊆
        smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0) hI hIn hcompat

variable (E) in
/-- **`ℛ ⊆ ℛ*` for rows ending at their pole, from good subsequences**, over the primed lower
bound and the subsequence principle. -/
theorem limitRowRegularStarPole_of_good_subseq
    (hlow : ∀ [NeZero (Module.finrank ℝ E)], NashSmallScaleLowerBoundStatement'.{u} E)
    (hsub : LimitRowWindowSmoothSubseqStatement.{u} E) :
    LimitRowRegularStarPoleStatement.{u} E := by
  intro _ Y Z hpole hlim φ R C hZ a M hS hI hIn hcompat
  exact limitRowRegularStar_of_at hlim hsub
    (fun φ R C hZ hg => limitRowRegularStarAt_of_pole hlow hpole hlim hZ hg)
    φ R C hZ a M hS hI hIn hcompat

variable (E) in
/-- **`ℛ ⊆ ℛ*` on limit rows from good subsequences**, over the primed lower bound, the
subsequence principle and the general-row cover child
`LimitRowWindowStarSpaceTimeCoverGoodStatement`. -/
theorem limitRowRegularStar_of_good_subseq
    (hlow : ∀ [NeZero (Module.finrank ℝ E)], NashSmallScaleLowerBoundStatement'.{u} E)
    (hsub : LimitRowWindowSmoothSubseqStatement.{u} E)
    (hcov : LimitRowWindowStarSpaceTimeCoverGoodStatement.{u} E) :
    LimitRowRegularStarStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hS hI hIn hcompat
  exact limitRowRegularStar_of_at hlim hsub
    (fun φ R C hZ hg => limitRowRegularStarAt_of_cover hlow hlim hZ
      (hcov Y Z hlim φ R C hZ hg))
    φ R C hZ a M hS hI hIn hcompat

variable (E) in
/-- **`ℛ ⊆ ℛ*` for rows ending at their pole over the primed lower bound alone**, with the
subsequence principle discharged by `limitRowWindowSmoothRadius`. -/
theorem limitRowRegularStarPole_of_lowerBound
    (hlow : ∀ [NeZero (Module.finrank ℝ E)], NashSmallScaleLowerBoundStatement'.{u} E) :
    LimitRowRegularStarPoleStatement.{u} E :=
  limitRowRegularStarPole_of_good_subseq E hlow
    (limitRowWindowSmoothSubseq_of_smoothRadius limitRowWindowSmoothRadius)

variable (E) in
/-- **`ℛ ⊆ ℛ*` on limit rows over the primed lower bound and the general-row cover child**,
with the subsequence principle discharged by `limitRowWindowSmoothRadius`. -/
theorem limitRowRegularStar_of_lowerBound_cover
    (hlow : ∀ [NeZero (Module.finrank ℝ E)], NashSmallScaleLowerBoundStatement'.{u} E)
    (hcov : LimitRowWindowStarSpaceTimeCoverGoodStatement.{u} E) :
    LimitRowRegularStarStatement.{u} E :=
  limitRowRegularStar_of_good_subseq E hlow
    (limitRowWindowSmoothSubseq_of_smoothRadius limitRowWindowSmoothRadius) hcov

end RicciFlow.Bamler.Structure
