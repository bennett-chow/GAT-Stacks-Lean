/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularStar
import RicciFlow.Bamler.Structure.CanonicalSplittingRegularityGeneric

/-! # Radius transfer on limit-row windows, closed over the Nash-entropy transfer

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_NN_in_limit` (l.5245)
and Corollary `Cor_RRstar_RR` (l.5264), with Bamler I, arXiv:2008.07093v3, Theorem 10.2
(`ε`-regularity). The limit-row form of `BadRowWindowRadius.lean`, with the same proof.

* `LimitRowWindowNashTransferStatement E` (**child**, `Thm_NN_in_limit` (a), (c)): for
  every `ε > 0` there is `r > 0` with `𝒩_{x_i, T_i + t_i}(r²) ≥ -ε` for large `i`.
* `limitRowWindowRadiusTransfer_of_nashTransfer`: `LimitRowWindowRadiusTransferStatement E`
  over the child, using `exists_entropy_regularity_scale_model` (Theorem 10.2 in the model
  `E`) and the slab margin `shiftStart → -∞`.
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

variable (E) in
/-- **Child (Nash-entropy transfer; Bamler III `Thm_NN_in_limit` (a), (c), l.5245, with
`Cor_RRstar_RR`, l.5264).** If `x_∞` is regular and `x_i → x_∞` within the window
correspondence, then for every `ε > 0` there is a scale `r > 0` such that for large `i`
the pointed Nash entropy of the `i`-th row at `x_i`, untranslated time `T_i + t_i`, scale
`r²`, is at least `-ε`. True: by (c), `𝒩_{x_∞}(r²) ≥ -ε/2` for small `r` with
`t_∞ - r² > a` and `dν_{x_∞; t_∞ - r²}(𝒮*) = 0` (a.e. `r`, `Thm_SS_dimension_bound_limit`);
by (a), `𝒩_{x_i, t_i}(r²) → 𝒩_{x_∞}(r²)`. By `Cor_RRstar_RR` no further subsequence is
needed (any subsequence has a further one allowing `Lem_tdrrm`, and `r` depends on `x_∞`
only). The source states `Thm_NN_in_limit` in the limit-row setting `subsec_setup_limit`;
the bad-row form `BadRowWindowNashTransferStatement` is its specialization
(`badRowWindowNashTransfer_of_limitRow`). -/
def LimitRowWindowNashTransferStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ W : ∀ o, (limitRowWindow Z φ R M a o).flow.SpaceTime,
        W none ∈ (limitRowWindow Z φ R M a none).flow.regularPart →
        (limitRowWindowCorrespondence Z φ R C M a).PointConvergesWithin
          (fun o => (W o).time) (fun o => (W o).point) (∅ ∩ Ioo a 0) →
        ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ᶠ k in atTop,
          -ε ≤ pointedNashEntropy (Z (φ (k + M))).S.base.metric (Z (φ (k + M))).K
            ((Z (φ (k + M))).T + (W (some k)).time - r ^ 2)
            ((Z (φ (k + M))).T + (W (some k)).time)
            (limitRowWindowRowPoint Z φ R M a k (W (some k)))

/-- **Radius transfer (`Thm_NN_in_limit` (b), Bamler I Theorem 10.2), closed over the
Nash-entropy transfer child.** -/
theorem limitRowWindowRadiusTransfer_of_nashTransfer
    (hnash : LimitRowWindowNashTransferStatement.{u} E) :
    LimitRowWindowRadiusTransferStatement.{u} E := by
  intro _ Y Z hlim φ R C hX a M hS W hW hconv
  obtain ⟨ε, hε, -, hreg⟩ := exists_entropy_regularity_scale_model.{u} (E := E)
  obtain ⟨r, hr, hev⟩ := hnash Y Z hlim φ R C hX a M hS W hW hconv ε hε
  have hstart : Tendsto (fun k => (Z (φ (k + M))).shiftStart) atTop atBot :=
    (LimitRow.shiftStart_tendsto_atBot Z hlim).comp
      (hX.1.tendsto_atTop.comp (tendsto_add_atTop_nat M))
  have hrad : ∀ᶠ k in atTop, ENNReal.ofReal (ε * r) ≤ curvatureRadius (Z (φ (k + M))).S
      (limitRowWindowRowPoint Z φ R M a k (W (some k)))
      ((Z (φ (k + M))).T + (W (some k)).time) := by
    filter_upwards [hev, hstart.eventually_le_atBot (a - r ^ 2)] with k hk hk2
    have hmem : ((W (some k)).time : ℝ) ∈ Icc (Z (φ (k + M))).shiftStart 0 ∩ Ioo a 0 :=
      (W (some k)).time.2.1
    have hT := (Z (φ (k + M))).shiftStart_eq
    refine hreg (Z (φ (k + M))).M (Z (φ (k + M))).D (Z (φ (k + M))).S
      (Z (φ (k + M))).interval (Z (φ (k + M))).regular (Z (φ (k + M))).flow
      (Z (φ (k + M))).K (Z (φ (k + M))).kernel _ _ r hr ?_ hk
    intro s hs
    apply (Z (φ (k + M))).window
    constructor
    · linarith [hs.1, hmem.2.1]
    · linarith [hs.2, hmem.1.2]
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε * r) := ENNReal.ofReal_pos.mpr (mul_pos hε hr)
  exact hpos.trans_le (le_liminf_of_le (by isBoundedDefault) hrad)

end RicciFlow.Bamler.Structure
