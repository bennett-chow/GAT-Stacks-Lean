/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashTransferCore
import RicciFlow.Bamler.Structure.LimitRowRegularStarRadius
import RicciFlow.Bamler.Structure.NoncollapsedChartRealization

/-! # The consumers of the Nash-entropy transfer core

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_NN_in_limit` (l.5245) and
Corollary `Cor_RRstar_RR` (l.5264), with Bamler I, arXiv:2008.07093v3, Theorem 10.2
(`ε`-regularity, `exists_entropy_regularity_scale_model`).

Both bridges use the core `NashTransferCoreStatement E` alone:

* `noncollapsedRadiusTransfer_of_nashTransferCore`: `NoncollapsedRadiusTransferStatement E`
  (the rows of a `NoncollapsedFLimit` are whole support rows);
* `limitRowWindowNashTransfer_of_nashTransferCore`: `LimitRowWindowNashTransferStatement E`
  (the window rows are the translated slab support rows restricted to `Ioo a 0`; the entropy
  is moved back to the original time by `pointedNashEntropy_parabolic_rescale`).

Corollaries: the window radius transfer, and `R ⊆ R*`, `R* = R` below the final time for a
general `T_∞`.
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

/-! ## The noncollapsed `𝔽`-limit -/

section Noncollapsed

variable [NeZero (Module.finrank ℝ E)]

/-- The `k`-th row of an `𝔽`-limit as a whole noncollapsed support row. -/
def NoncollapsedFLimit.nashSupportRow {S : ClosedPointedRicciSequence.{u} E} {τ₀ Y₀ : ℝ}
    (hnc : S.IsNoncollapsed τ₀ Y₀) (L : NoncollapsedFLimit S) (k : ℕ) :
    NashSupportRow.{u} E τ₀ Y₀ (L.pairs (some k)) where
  M := S.M (L.subsequence k)
  D := S.domain (L.subsequence k)
  ordConnected := S.ordConnected _
  metric := S.metric _
  isRicciFlowOn := S.isRicciFlowOn _
  kernel := S.kernel _
  isKernel := S.isKernel _
  top := S.time
  isGreatest := S.isGreatest _
  pole := S.pole _
  ambient_subset := subset_rfl
  noncollapsed_mem := hnc.2.1 _
  noncollapsed := hnc.2.2 _
  point := L.rowPoint k
  realize := Or.inl ⟨HEq.rfl, fun z z' h => by obtain rfl := eq_of_heq h; rfl⟩

/-- **Bridge (ii): the general-`T_∞` curvature-radius transfer from the core.** The core gives
`r` with `[t_k - r², t_k] ⊆ I_k` and `𝒩_{x_k,t_k}(r²) ≥ -ε` for large `k`, `ε` the constant
of Bamler I, Theorem 10.2, which then gives `r_Rm(x_k) ≥ ε r`. -/
theorem noncollapsedRadiusTransfer_of_nashTransferCore
    (hcore : NashTransferCoreStatement.{u} E) : NoncollapsedRadiusTransferStatement.{u} E := by
  intro S τ₀ Y₀ hnc L X hreg hlt hconv
  obtain ⟨ε, hε, -, hrad⟩ := exists_entropy_regularity_scale_model.{u} (E := E)
  obtain ⟨r, hr, hev⟩ := hcore L.pairs L.correspondence {S.time} L.setting τ₀ Y₀ hnc.1
    (L.nashSupportRow hnc) X hreg ⟨S.time, L.times_greatest.1, hlt⟩ hconv ε hε
  have hrad' : ∀ᶠ k in atTop, ENNReal.ofReal (ε * r) ≤ L.rowRadius k (X (some k)) := by
    filter_upwards [hev] with k hk
    exact hrad (S.M _) (S.timeInterval _) (S.solution _) (S.ordConnected _) (fun _ h => h)
      (S.isRicciFlowOn _) (S.kernel _) (S.isKernel _) _ _ r hr hk.1 hk.2
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε * r) := ENNReal.ofReal_pos.mpr (mul_pos hε hr)
  exact hpos.trans_le (le_liminf_of_le (by isBoundedDefault) hrad')

/-- **`R ⊆ R*` below the final time from the core** (Lane C's closure over the radius
transfer). -/
theorem noncollapsedRegularSubsetStar_of_nashTransferCore
    (hcore : NashTransferCoreStatement.{u} E) : NoncollapsedRegularSubsetStarStatement.{u} E :=
  noncollapsedRegularSubsetStar_of_radiusTransfer
    (noncollapsedRadiusTransfer_of_nashTransferCore hcore)

/-- **`R* = R` below the final time (Theorem 2.5) from the core.** -/
theorem noncollapsedRegularStar_of_nashTransferCore
    (hcore : NashTransferCoreStatement.{u} E) : NoncollapsedRegularStarStatement.{u} E :=
  noncollapsedRegularStar_of_radiusTransfer (noncollapsedRadiusTransfer_of_nashTransferCore hcore)

end Noncollapsed

/-! ## Limit-row windows -/

namespace LimitRow

variable {Y : ℝ}

/-- The translated slab starts at or below `-1`. -/
theorem shiftStart_le_neg_one (Z : LimitRow.{u} E Y) : Z.shiftStart ≤ -1 := by
  have h0 := Z.tolerance_mem.1
  have h1 : 1 ≤ Z.tolerance⁻¹ := (one_le_inv₀ h0).2 Z.tolerance_mem.2.le
  simp only [shiftStart, splittingStart, one_pow, mul_one, zero_sub]
  linarith

/-- Translated slab times map into the row domain. -/
theorem Icc_add_subset (Z : LimitRow.{u} E Y) {s t : ℝ} (hs : Z.shiftStart ≤ s) (ht : t ≤ 0) :
    Icc (Z.T + s) (Z.T + t) ⊆ Z.D.carrier := by
  intro y hy
  apply Z.window
  have h := Z.shiftStart_eq
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- **Translation of the pointed Nash entropy** (`pointedNashEntropy_parabolic_rescale` at scale
one): the translated row at `(s, t)` is the original row at `(T + s, T + t)`. -/
theorem pointedNashEntropy_shift (Z : LimitRow.{u} E Y) {s t : ℝ} (hst : s < t)
    (hwin : Icc (Z.T + s) (Z.T + t) ⊆ Z.D.carrier) (x : Z.M) :
    pointedNashEntropy Z.shiftMetric Z.shiftKernel s t x =
      pointedNashEntropy Z.S.base.metric Z.K (Z.T + s) (Z.T + t) x := by
  have h := pointedNashEntropy_parabolic_rescale
    (Z.kernel (Z.T + s) (Z.T + t) (by linarith) hwin) le_rfl (by linarith) le_rfl 1 one_pos Z.T x
  rw [show (1 : ℝ) * (Z.T + s - Z.T) = s by ring,
    show (1 : ℝ) * (Z.T + t - Z.T) = t by ring] at h
  exact h

/-- The noncollapsing of the translated row at its pole, at scale one. -/
theorem shift_noncollapsed (Z : LimitRow.{u} E Y) :
    -Y ≤ pointedNashEntropy Z.shiftMetric Z.shiftKernel (0 - 1) 0 Z.p := by
  rw [Z.pointedNashEntropy_shift (by norm_num)
    (Z.Icc_add_subset (by linarith [Z.shiftStart_le_neg_one]) le_rfl),
    show Z.T + (0 - 1) = Z.T - 1 by ring, add_zero]
  exact Z.entropy

end LimitRow

variable [NeZero (Module.finrank ℝ E)]

/-- The `k`-th window row as a translated slab support row restricted to the window. -/
def limitRowWindowNashSupportRow {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ)
    (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (M : ℕ) (a : ℝ) (k : ℕ) :
    NashSupportRow.{u} E 1 Y (limitRowWindow Z φ R M a (some k)) where
  M := (Z (φ (k + M))).M
  D := Icc (Z (φ (k + M))).shiftStart 0
  ordConnected := ordConnected_Icc
  metric := (Z (φ (k + M))).shiftMetric
  isRicciFlowOn := (Z (φ (k + M))).shift_isRicciFlowOn
  kernel := (Z (φ (k + M))).shiftKernel
  isKernel := (Z (φ (k + M))).shift_isEvolvingHeatKernelOn
  top := 0
  isGreatest := (Z (φ (k + M))).isGreatest_slab
  pole := (Z (φ (k + M))).p
  ambient_subset := inter_subset_left
  noncollapsed_mem := ⟨by linarith [(Z (φ (k + M))).shiftStart_le_neg_one], by norm_num⟩
  noncollapsed := (Z (φ (k + M))).shift_noncollapsed
  point := limitRowWindowRowPoint Z φ R M a k
  realize := Or.inr ⟨rfl, fun z z' h => by obtain rfl := eq_of_heq h; rfl⟩

/-- **Bridge (i): the window Nash-entropy transfer from the core.** The core gives `r` with
`[t_k - r², t_k]` in the translated slab and the translated entropy `≥ -ε`; translation gives
the original entropy at `T_k + t_k`. -/
theorem limitRowWindowNashTransfer_of_nashTransferCore
    (hcore : NashTransferCoreStatement.{u} E) : LimitRowWindowNashTransferStatement.{u} E := by
  intro _ Y Z hlim φ R C hX a M hS W hW hconv ε hε
  obtain ⟨r, hr, hev⟩ := hcore (limitRowWindow Z φ R M a)
    (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0) hS 1 Y one_pos
    (limitRowWindowNashSupportRow Z φ R M a) W hW (limitRowWindow_htop (W none)) hconv ε hε
  refine ⟨r, hr, ?_⟩
  filter_upwards [hev] with k hk
  obtain ⟨hsub, hN⟩ := hk
  change Icc _ _ ⊆ Icc (Z (φ (k + M))).shiftStart 0 at hsub
  change -ε ≤ pointedNashEntropy (Z (φ (k + M))).shiftMetric (Z (φ (k + M))).shiftKernel _ _
    (limitRowWindowRowPoint Z φ R M a k (W (some k))) at hN
  have hlt : ((W (some k)).time : ℝ) - r ^ 2 < (W (some k)).time :=
    sub_lt_self _ (pow_pos hr 2)
  have hmem := hsub (left_mem_Icc.2 hlt.le)
  have hmem' := hsub (right_mem_Icc.2 hlt.le)
  rw [(Z (φ (k + M))).pointedNashEntropy_shift hlt
    ((Z (φ (k + M))).Icc_add_subset hmem.1 hmem'.2)] at hN
  rw [add_sub_assoc]
  exact hN

/-- **The window radius transfer from the core.** -/
theorem limitRowWindowRadiusTransfer_of_nashTransferCore
    (hcore : NashTransferCoreStatement.{u} E) : LimitRowWindowRadiusTransferStatement.{u} E := by
  intro _
  exact limitRowWindowRadiusTransfer_of_nashTransfer
    (limitRowWindowNashTransfer_of_nashTransferCore hcore)

end RicciFlow.Bamler.Structure
