/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashSupportRowPrimeConsumers

/-! # The Nash-entropy transfer on limit-row windows, closed over (a) and (c)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_NN_in_limit` (a), (c)
(l.5245, proof l.5276–5323), with Corollary `Cor_RRstar_RR` (l.5264) and Theorem
`Thm_SS_dimension_bound_limit` (b) (l.4996). The setting is the limit-row window
`limitRowWindow Z φ R M a` of `LimitRowRegularStarRadius.lean`, whose rows are the translated
slab support rows of the poles restricted to `Ioo a 0` (`limitRowWindowNashSupportRow'`, pole
time `0`).

* `LimitRowWindowEntropyConvergenceStatement E` (**child**, `Thm_NN_in_limit` (a)).
* `LimitRowWindowSmallScaleStatement E` (**child**, `Thm_NN_in_limit` (c) with
  `Thm_SS_dimension_bound_limit` (b)).
* `limitRowWindowNashTransfer_of_children`: the frozen `LimitRowWindowNashTransferStatement E`
  over the two children.
* `limitRowWindowEntropyConvergence_of_prime`, `limitRowWindowSmallScale_of_prime`: each child is
  the specialization of the setting-free primed child (`NashSupportRowPrime.lean`) to the window
  rows, so the children are no stronger than the core's.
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
/-- **Child (a): convergence of the row Nash entropies on limit-row windows** (Bamler III
`Thm_NN_in_limit` (a), l.5251, proof l.5276–5302; along the whole sequence, see
`Cor_RRstar_RR`, l.5264). If `x_k → x_∞` within the window correspondence, `t_∞ - r²` is a
window limit time and `ν_{x_∞; t_∞ - r²}(𝒮*) = 0`, then the row entropies
`𝒩_{x_k, T_k + t_k}(r²)` (untranslated time) converge to the intrinsic `𝒩_{x_∞}(r²)`.

*Why true.* The rows are noncollapsed slab support rows with pole time `0`; the source proof
(uniform floor `𝒩 ≥ -C` from `Lem_conv_P_star`, bounds `f ≥ -C`, `∫ e^{-f/2} ≤ C`, smooth
convergence on `R*` by Bamler II Theorem 9.21, and `ν(𝒮*) = 0`) applies verbatim. It is the
specialization of `NashTransferEntropyConvergenceStatement'`
(`limitRowWindowEntropyConvergence_of_prime`). -/
def LimitRowWindowEntropyConvergenceStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ)
      (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
      (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
      (X : ∀ o, (limitRowWindow Z φ R M a o).flow.SpaceTime) (r : ℝ), 0 < r →
      ∀ hbase : ((X none).time : ℝ) - r ^ 2 ∈ (limitRowWindow Z φ R M a none).times,
      (limitRowWindowCorrespondence Z φ R C M a).PointConvergesWithin
          (fun o => (X o).time) (fun o => (X o).point) (∅ ∩ Ioo a 0) →
      (limitRowWindow Z φ R M a none).flow.kernel ⟨_, hbase⟩ (X none).time
          (show ((X none).time : ℝ) - r ^ 2 ≤ (X none).time from sub_le_self _ (sq_nonneg r))
          (X none).point
          {y | (⟨⟨_, hbase⟩, y⟩ : (limitRowWindow Z φ R M a none).flow.SpaceTime) ∉
            smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0)
              hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0 →
      Tendsto (fun k => pointedNashEntropy (Z (φ (k + M))).S.base.metric (Z (φ (k + M))).K
          ((Z (φ (k + M))).T + (X (some k)).time - r ^ 2)
          ((Z (φ (k + M))).T + (X (some k)).time)
          (limitRowWindowRowPoint Z φ R M a k (X (some k))))
        atTop (𝓝 (limitPointedNash (limitRowWindow Z φ R M a none).flow
          (Module.finrank ℝ E) (X none) (r ^ 2)))

variable (E) in
/-- **Child (c): small entropy at small good scales at regular window points** (Bamler III
`Thm_NN_in_limit` (c), l.5256, proof l.5306–5323, with `Thm_SS_dimension_bound_limit` (b),
l.4996, and the remark l.5261). At a regular point `z` of the window limit, for every `ε > 0`
there is `r > 0` with `t(z) - r²` a window limit time, `ν_{z; t(z) - r²}(𝒮*) = 0`, and
`𝒩_z(r²) ≥ -ε`.

*Why true.* By (c), `𝒩_z(r²) → 0` as `r ↘ 0` along the scales with the null condition, which
holds for a.e. `r`; `t(z) - r²` is a window time for small `r` since `t(z) > a`. It is the
specialization of `NashTransferSmallScaleStatement'` (`limitRowWindowSmallScale_of_prime`). -/
def LimitRowWindowSmallScaleStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ)
      (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
      (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
      (z : (limitRowWindow Z φ R M a none).flow.SpaceTime),
      z ∈ (limitRowWindow Z φ R M a none).flow.regularPart →
      ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
        ∃ hbase : (z.time : ℝ) - r ^ 2 ∈ (limitRowWindow Z φ R M a none).times,
        (limitRowWindow Z φ R M a none).flow.kernel ⟨_, hbase⟩ z.time
            (show (z.time : ℝ) - r ^ 2 ≤ z.time from sub_le_self _ (sq_nonneg r)) z.point
            {y | (⟨⟨_, hbase⟩, y⟩ : (limitRowWindow Z φ R M a none).flow.SpaceTime) ∉
              smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0)
                hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0 ∧
        -ε ≤ limitPointedNash (limitRowWindow Z φ R M a none).flow (Module.finrank ℝ E) z
          (r ^ 2)

/-- **The window Nash-entropy transfer, closed over (a) and (c).** Child (c) at `ε / 2` gives a
good scale `r`; child (a) at `r` makes the row entropies eventually `> -ε`. -/
theorem limitRowWindowNashTransfer_of_children
    (ha : LimitRowWindowEntropyConvergenceStatement.{u} E)
    (hc : LimitRowWindowSmallScaleStatement.{u} E) :
    LimitRowWindowNashTransferStatement.{u} E := by
  intro _ Y Z hlim φ R C hX a M hS W hW hconv ε hε
  have hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial := fun o =>
    hS.nontrivial_times o ⟨_, (W o).time.2⟩
  obtain ⟨r, hr, hbase, hnull, hN⟩ :=
    hc Y Z hlim φ R C hX a M hS hIn (W none) hW (ε / 2) (half_pos hε)
  refine ⟨r, hr, ?_⟩
  have hlim' := ha Y Z hlim φ R C hX a M hS hIn W r hr hbase hconv hnull
  have hlt : -ε < limitPointedNash (limitRowWindow Z φ R M a none).flow
      (Module.finrank ℝ E) (W none) (r ^ 2) := by
    linarith
  filter_upwards [hlim'.eventually (lt_mem_nhds hlt)] with k hk
  exact hk.le

/-- **Child (a) from the setting-free primed child (a).** The window rows are the
restriction-branch rows `limitRowWindowNashSupportRow'` with pole time `0`; translation
(`LimitRow.pointedNashEntropy_shift`) moves the entropy back to the original time. -/
theorem limitRowWindowEntropyConvergence_of_prime
    (ha : ∀ [NeZero (Module.finrank ℝ E)], NashTransferEntropyConvergenceStatement'.{u} E) :
    LimitRowWindowEntropyConvergenceStatement.{u} E := by
  intro _ Y Z _ φ R C _ a M hS hIn X r hr hbase hconv hnull
  refine (ha (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
    (∅ ∩ Ioo a 0) hS hIn 1 Y one_pos (limitRowWindowNashSupportRow' Z φ R M a)
    ⟨0, fun _ => le_rfl⟩ X r hr hbase hconv hnull).congr' ?_
  filter_upwards [NashSupportRow.eventually_Icc_subset hS
    (fun k => (limitRowWindowNashSupportRow' Z φ R M a k).toNashSupportRow) X hbase hconv]
    with k hsub
  change Icc _ _ ⊆ Icc (Z (φ (k + M))).shiftStart 0 at hsub
  change pointedNashEntropy (Z (φ (k + M))).shiftMetric (Z (φ (k + M))).shiftKernel _ _
    (limitRowWindowRowPoint Z φ R M a k (X (some k))) = _
  have hlt : ((X (some k)).time : ℝ) - r ^ 2 < (X (some k)).time :=
    sub_lt_self _ (pow_pos hr 2)
  have hmem := hsub (left_mem_Icc.2 hlt.le)
  have hmem' := hsub (right_mem_Icc.2 hlt.le)
  rw [(Z (φ (k + M))).pointedNashEntropy_shift hlt
    ((Z (φ (k + M))).Icc_add_subset hmem.1 hmem'.2), add_sub_assoc]

/-- **Child (c) from the setting-free primed child (c)**, at the window rows. -/
theorem limitRowWindowSmallScale_of_prime
    (hc : ∀ [NeZero (Module.finrank ℝ E)], NashTransferSmallScaleStatement'.{u} E) :
    LimitRowWindowSmallScaleStatement.{u} E := by
  intro _ Y Z _ φ R C _ a M hS hIn z hz ε hε
  exact hc (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
    (∅ ∩ Ioo a 0) hS hIn 1 Y one_pos (limitRowWindowNashSupportRow' Z φ R M a)
    ⟨0, fun _ => le_rfl⟩ z hz (limitRowWindow_htop z) ε hε

end RicciFlow.Bamler.Structure
