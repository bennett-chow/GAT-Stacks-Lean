/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashSupportRowPrime
import RicciFlow.Bamler.Structure.NashTransferCoreConsumers

/-! # The consumers of the primed Nash-entropy transfer core

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_NN_in_limit` (l.5245) and
Corollary `Cor_RRstar_RR` (l.5264), with Bamler I, Theorem 10.2.

Both consumers of `NashTransferCoreStatement` go through from the primed core:

* `NoncollapsedFLimit.nashSupportRow'`: the rows of a `NoncollapsedFLimit` are whole support
  rows, hence restriction-branch rows (`MetricFlowPair.restrict_self_of_times_eq`); their pole
  times are the common final time `S.time`, a uniform bound.
* `limitRowWindowNashSupportRow'`: the window rows are restrictions to `Ioo a 0` of the
  translated slab support rows, with pole time `0`.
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
  [NeZero (Module.finrank ℝ E)]

/-- The `k`-th row of an `𝔽`-limit as a restriction-branch support row (restriction to the
whole domain). -/
def NoncollapsedFLimit.nashSupportRow' {S : ClosedPointedRicciSequence.{u} E} {τ₀ Y₀ : ℝ}
    (hnc : S.IsNoncollapsed τ₀ Y₀) (L : NoncollapsedFLimit S) (k : ℕ) :
    NashSupportRow'.{u} E τ₀ Y₀ (L.pairs (some k)) where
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
  realize := ⟨(MetricFlowPair.restrict_self_of_times_eq _ rfl).symm, fun z z' h => by
    have hz := NashSupportRow'.point_spec_self (L.pairs (some k)) rfl z z' h
    subst hz
    rfl⟩

/-- The pole times of the `𝔽`-limit rows are bounded (by the common final time). -/
theorem NoncollapsedFLimit.nashSupportRow'_top_le {S : ClosedPointedRicciSequence.{u} E}
    {τ₀ Y₀ : ℝ} (hnc : S.IsNoncollapsed τ₀ Y₀) (L : NoncollapsedFLimit S) :
    ∃ T : ℝ, ∀ k, (L.nashSupportRow' hnc k).top ≤ T :=
  ⟨S.time, fun _ => le_rfl⟩

/-- **Bridge (ii), primed**: the general-`T_∞` curvature-radius transfer from the primed
core, as in `noncollapsedRadiusTransfer_of_nashTransferCore`. -/
theorem noncollapsedRadiusTransfer_of_nashTransferCore'
    (hcore : NashTransferCoreStatement'.{u} E) : NoncollapsedRadiusTransferStatement.{u} E := by
  intro S τ₀ Y₀ hnc L X hreg hlt hconv
  obtain ⟨ε, hε, -, hrad⟩ := exists_entropy_regularity_scale_model.{u} (E := E)
  obtain ⟨r, hr, hev⟩ := hcore L.pairs L.correspondence {S.time} L.setting τ₀ Y₀ hnc.1
    (L.nashSupportRow' hnc) (L.nashSupportRow'_top_le hnc) X hreg
    ⟨S.time, L.times_greatest.1, hlt⟩ hconv ε hε
  have hrad' : ∀ᶠ k in atTop, ENNReal.ofReal (ε * r) ≤ L.rowRadius k (X (some k)) := by
    filter_upwards [hev] with k hk
    exact hrad (S.M _) (S.timeInterval _) (S.solution _) (S.ordConnected _) (fun _ h => h)
      (S.isRicciFlowOn _) (S.kernel _) (S.isKernel _) _ _ r hr hk.1 hk.2
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε * r) := ENNReal.ofReal_pos.mpr (mul_pos hε hr)
  exact hpos.trans_le (le_liminf_of_le (by isBoundedDefault) hrad')

/-- **`R ⊆ R*` below the final time from the primed core.** -/
theorem noncollapsedRegularSubsetStar_of_nashTransferCore'
    (hcore : NashTransferCoreStatement'.{u} E) : NoncollapsedRegularSubsetStarStatement.{u} E :=
  noncollapsedRegularSubsetStar_of_radiusTransfer
    (noncollapsedRadiusTransfer_of_nashTransferCore' hcore)

/-- **`R* = R` below the final time (Theorem 2.5) from the primed core.** -/
theorem noncollapsedRegularStar_of_nashTransferCore'
    (hcore : NashTransferCoreStatement'.{u} E) : NoncollapsedRegularStarStatement.{u} E :=
  noncollapsedRegularStar_of_radiusTransfer
    (noncollapsedRadiusTransfer_of_nashTransferCore' hcore)

/-- The `k`-th window row as a restriction-branch support row, with pole time `0`. -/
def limitRowWindowNashSupportRow' {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ)
    (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (M : ℕ) (a : ℝ) (k : ℕ) :
    NashSupportRow'.{u} E 1 Y (limitRowWindow Z φ R M a (some k)) where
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
  realize := ⟨rfl, fun z z' h => by obtain rfl := eq_of_heq h; rfl⟩

/-- **Bridge (i), primed**: the window Nash-entropy transfer from the primed core, as in
`limitRowWindowNashTransfer_of_nashTransferCore`. -/
theorem limitRowWindowNashTransfer_of_nashTransferCore'
    (hcore : NashTransferCoreStatement'.{u} E) : LimitRowWindowNashTransferStatement.{u} E := by
  intro _ Y Z hlim φ R C hX a M hS W hW hconv ε hε
  obtain ⟨r, hr, hev⟩ := hcore (limitRowWindow Z φ R M a)
    (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0) hS 1 Y one_pos
    (limitRowWindowNashSupportRow' Z φ R M a) ⟨0, fun _ => le_rfl⟩ W hW
    (limitRowWindow_htop (W none)) hconv ε hε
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

/-- **The window radius transfer from the primed core.** -/
theorem limitRowWindowRadiusTransfer_of_nashTransferCore'
    (hcore : NashTransferCoreStatement'.{u} E) : LimitRowWindowRadiusTransferStatement.{u} E := by
  intro _
  exact limitRowWindowRadiusTransfer_of_nashTransfer
    (limitRowWindowNashTransfer_of_nashTransferCore' hcore)

end RicciFlow.Bamler.Structure
