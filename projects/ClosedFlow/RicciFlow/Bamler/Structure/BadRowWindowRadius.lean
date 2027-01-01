/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.BadRowRegularStar
import RicciFlow.Bamler.Structure.CanonicalSplittingRegularityGeneric

/-! # Radius transfer on bad-row windows, closed over the Nash-entropy transfer

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_NN_in_limit` (l.5245)
and Corollary `Cor_RRstar_RR` (l.5264), with Bamler I, arXiv:2008.07093v3, Theorem 10.2
(`ε`-regularity). At a regular point `x_∞` of the window limit and row points `x_i → x_∞`
within the window correspondence, the pointed Nash entropies of the rows at `x_i` and a
small fixed scale `r²` are eventually `≥ -ε`, for any prescribed `ε > 0`; with `ε` the
`ε`-regularity constant, Theorem 10.2 gives `r_Rm(x_i) ≥ ε r` for large `i`.

* `BadRowWindowNashTransferStatement E n` (**child**, `Thm_NN_in_limit` (a), (c)): for
  every `ε > 0` there is `r > 0` with `𝒩_{x_i, T_i + t_i}(r²) ≥ -ε` for large `i`.
* `badRowWindowRadiusTransfer_of_nashTransfer`: `BadRowWindowRadiusTransferStatement E n`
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
only). -/
def BadRowWindowNashTransferStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (badRowFamily X φ R o).flow)
        (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ (a : ℝ) (M : ℕ),
      Setting (badRowWindow X φ R M a) (badRowWindowCorrespondence X φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ Z : ∀ o, (badRowWindow X φ R M a o).flow.SpaceTime,
        Z none ∈ (badRowWindow X φ R M a none).flow.regularPart →
        (badRowWindowCorrespondence X φ R C M a).PointConvergesWithin
          (fun o => (Z o).time) (fun o => (Z o).point) (∅ ∩ Ioo a 0) →
        ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ᶠ k in atTop,
          -ε ≤ pointedNashEntropy (X (φ (k + M))).S.base.metric (X (φ (k + M))).K
            ((X (φ (k + M))).T + (Z (some k)).time - r ^ 2)
            ((X (φ (k + M))).T + (Z (some k)).time)
            (badRowWindowRowPoint X φ R M a k (Z (some k)))

/-- **Radius transfer (`Thm_NN_in_limit` (b), Bamler I Theorem 10.2), closed over the
Nash-entropy transfer child.** -/
theorem badRowWindowRadiusTransfer_of_nashTransfer {n : ℕ}
    (hnash : BadRowWindowNashTransferStatement.{u} E n) :
    BadRowWindowRadiusTransferStatement.{u} E n := by
  intro _ hn Y X hlim φ R C hX a M hS Z hZ hconv
  obtain ⟨ε, hε, -, hreg⟩ := exists_entropy_regularity_scale_model.{u} (E := E)
  obtain ⟨r, hr, hev⟩ := hnash hn Y X hlim φ R C hX a M hS Z hZ hconv ε hε
  have hstart : Tendsto (fun k => (X (φ (k + M))).shiftStart) atTop atBot :=
    (CodimTwoBadRowGen.shiftStart_tendsto_atBot X hlim).comp
      (hX.1.tendsto_atTop.comp (tendsto_add_atTop_nat M))
  have hrad : ∀ᶠ k in atTop, ENNReal.ofReal (ε * r) ≤ curvatureRadius (X (φ (k + M))).S
      (badRowWindowRowPoint X φ R M a k (Z (some k)))
      ((X (φ (k + M))).T + (Z (some k)).time) := by
    filter_upwards [hev, hstart.eventually_le_atBot (a - r ^ 2)] with k hk hk2
    have hmem : ((Z (some k)).time : ℝ) ∈ Icc (X (φ (k + M))).shiftStart 0 ∩ Ioo a 0 :=
      (Z (some k)).time.2.1
    have hT := (X (φ (k + M))).shiftStart_eq
    refine hreg (X (φ (k + M))).M (X (φ (k + M))).D (X (φ (k + M))).S
      (X (φ (k + M))).interval (X (φ (k + M))).regular (X (φ (k + M))).flow
      (X (φ (k + M))).K (X (φ (k + M))).kernel _ _ r hr ?_ hk
    intro s hs
    apply (X (φ (k + M))).window
    constructor
    · linarith [hs.1, hmem.2.1]
    · linarith [hs.2, hmem.1.2]
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε * r) := ENNReal.ofReal_pos.mpr (mul_pos hε hr)
  exact hpos.trans_le (le_liminf_of_le (by isBoundedDefault) hrad)

end RicciFlow.Bamler.Structure
