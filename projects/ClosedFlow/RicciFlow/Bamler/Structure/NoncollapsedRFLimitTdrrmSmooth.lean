/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitTdrrm
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSubseq
import RicciFlow.Bamler.Structure.Box210RowPole
import RicciFlow.Bamler.Structure.BoxThm25
import RicciFlow.Bamler.Structure.NashEntropyConvergence
import RicciFlow.Bamler.MetricFlow.SmoothSetTimeRestriction

/-! # The smooth child of `Lem_tdrrm`: `Cl_rrm_RRstar_conv` (a)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_RRstar_conv` (a), l.4777–4787.
`NoncollapsedRFLimitTdrrmSmoothStatement` (`NoncollapsedRFLimitTdrrm.lean`) is proved.

Pass to the subsequence setting `L.subseq κ hκ` (`smoothSet_subseq_toSetting`), where the row
points `ys` and `x` form a family converging within `𝔉 ∘ κ`. Pick `c > 0` below
`liminf r_Rm(ys_k)` and a limit time `t(x) - r²`. The uniform Nash floor at converging row
points (`box210BoundsRowFloor`: `Lem_conv_P_star`, `Prop_NN_variation_bound` and the
noncollapsing (2.13)) gives `𝒩_{ys_k}(r²) ≥ -Y` for large `k`; with `r_Rm(ys_k) > c` and a scale
`ρ ≤ min(c/(2n), r, 1, -t(x)/2)` the rows give regular charts with the bounds of Definition 9.20
(`exists_rowRegularChart`: `|Rm| ≤ ρ⁻²`, unscathed, Bamler I's volume noncollapsing), and
`isSmoothAt_of_eventually_chart_bounds` assembles the witness; the terminal clause is void since
`(-T_∞, 0)` has no greatest element. The argument is that of `bamStruct_thm_2_5_of_children`
with the radius floor taken from the hypothesis instead of a transfer statement.

Box #6, `bamStruct_thm_2_5*`, `RadiusTransfer`, `NashTransfer`, `Cor_RRstar_RR`,
`Box210NullEveryStatement`, the star covers and `ℛ = ℛ*` are not used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence RicciFlow.Bamler.Volume
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

namespace NoncollapsedRFLimit

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
  (κ : ℕ → ℕ) (hκ : StrictMono κ)

/-- **The limit point and row points along `κ`**, as a family of the subsequence setting. -/
def tdrrmSubseqPoint (x : L.flow.SpaceTime)
    (ys : ∀ k, (pairFamily L.toSmoothSeq Tinf L.limit (some (κ k))).flow.SpaceTime) :
    ∀ o, (pairFamily (L.subseq κ hκ).toSmoothSeq Tinf (L.subseq κ hκ).limit o).flow.SpaceTime
  | none => x
  | some k => ys k

/-- Point convergence within a correspondence is invariant under heterogeneously equal families,
correspondences, times and points (a copy of `PointConvergesWithin.of_heq`). -/
private theorem pointConvergesWithin_of_heq {I₁ I₂ : Option ℕ → Set ℝ}
    {F₁ : ∀ o, MetricFlow.{0} (I₁ o)} {F₂ : ∀ o, MetricFlow.{0} (I₂ o)} {A : Set ℝ}
    {C₁ : Correspondence.{0, 0} F₁ A} {C₂ : Correspondence.{0, 0} F₂ A}
    (hI : I₁ = I₂) (hF : HEq F₁ F₂) (hC : HEq C₁ C₂) {T₁ : ∀ o, I₁ o} {T₂ : ∀ o, I₂ o}
    (hT : HEq T₁ T₂) {x₁ : ∀ o, (F₁ o).Slice (T₁ o)} {x₂ : ∀ o, (F₂ o).Slice (T₂ o)}
    (hx : HEq x₁ x₂) {J : Set ℝ} (h : C₂.PointConvergesWithin T₂ x₂ J) :
    C₁.PointConvergesWithin T₁ x₁ J := by
  subst hI
  obtain rfl := eq_of_heq hF
  obtain rfl := eq_of_heq hC
  obtain rfl := eq_of_heq hT
  obtain rfl := eq_of_heq hx
  exact h

/-- **Convergence along `κ` is convergence in the subsequence setting** (heterogeneous
transport along `pairFamily_comp_heq` and `subseq_C_heq`). -/
theorem tdrrmConverges_subseq (x : L.flow.SpaceTime)
    (ys : ∀ k, (pairFamily L.toSmoothSeq Tinf L.limit (some (κ k))).flow.SpaceTime)
    (h : L.TdrrmConverges κ x ys) :
    (L.subseq κ hκ).C.PointConvergesWithin (fun o => (L.tdrrmSubseqPoint κ hκ x ys o).time)
      (fun o => (L.tdrrmSubseqPoint κ hκ x ys o).point) ∅ := by
  refine pointConvergesWithin_of_heq (pairFamily_comp_times_eq L.toSmoothSeq κ Tinf L.limit)
    (pairFamily_comp_flow_heq L.toSmoothSeq κ Tinf L.limit) (L.subseq_C_heq κ hκ)
    (T₂ := fun o =>
      (extend (P := fun o => pairFamily L.toSmoothSeq Tinf L.limit (o.map κ)) x ys o).time)
    (x₂ := fun o =>
      (extend (P := fun o => pairFamily L.toSmoothSeq Tinf L.limit (o.map κ)) x ys o).point)
    ?_ ?_ h
  · refine Function.hfunext rfl fun o o' h => ?_
    obtain rfl := eq_of_heq h
    cases o <;> rfl
  · refine Function.hfunext rfl fun o o' h => ?_
    obtain rfl := eq_of_heq h
    cases o <;> rfl

end NoncollapsedRFLimit

/-- **`NoncollapsedRFLimitTdrrmSmoothStatement`** (`Cl_rrm_RRstar_conv` (a), l.4777–4787). -/
theorem noncollapsedRFLimitTdrrmSmooth : NoncollapsedRFLimitTdrrmSmoothStatement := by
  intro n _ Y₀ τ₀ Tinf L hS hIn κ hκ x ys hys hlim
  rw [NoncollapsedRFLimit.tdrrmSmoothSet, ← L.smoothSet_subseq_toSetting κ hκ hS hIn]
  set L' := L.subseq κ hκ with hL'
  have hS' := L'.toSetting (empty_subset L'.J)
  set X := L.tdrrmSubseqPoint κ hκ x ys with hX
  have hconv := L.tdrrmConverges_subseq κ hκ x ys hys
  rw [← hX] at hconv
  change IsSmoothAt _ _ _ _ _ (X none)
  -- A radius floor `c` below the `liminf`.
  obtain ⟨c, -, hc, hclt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlim
  have hcpos : 0 < c := ENNReal.ofReal_pos.mp hc
  -- A limit time `t(x) - r²`.
  have htL : ((X none).time : ℝ) ∈ limitTimes Tinf := L.limit.subset (X none).time.2
  have ht0 : ((X none).time : ℝ) < 0 := htL.1
  obtain ⟨s, hs, hst⟩ := limitTimes_leftOpen Tinf _ htL
  set r : ℝ := Real.sqrt (((X none).time : ℝ) - s) with hr_def
  have hr : 0 < r := Real.sqrt_pos.2 (sub_pos.2 hst)
  have hr2 : r ^ 2 = ((X none).time : ℝ) - s := Real.sq_sqrt (sub_pos.2 hst).le
  have hbase : ((X none).time : ℝ) - r ^ 2 ∈ L'.limit.times := by
    rw [hr2, sub_sub_cancel]
    exact L.fullyDefined hs
  -- The uniform Nash floor at the converging row points.
  obtain ⟨B, hB⟩ := box210BoundsRowFloor L' (fun o => (X o).time) (fun o => (X o).point) hconv
    (r ^ 2) (pow_pos hr 2) hbase
  have hTt : Tendsto (fun k => ((X (some k)).time : ℝ)) atTop (𝓝 ((X none).time : ℝ)) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  let ρ : ℝ := min (c / (2 * n)) (min r (min 1 (-((X none).time : ℝ) / 2)))
  have hρ : 0 < ρ := lt_min (by positivity) (lt_min hr (lt_min one_pos (by linarith)))
  have hρ1 : ρ ≤ c / (2 * n) := min_le_left _ _
  have hρr : ρ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ3 : ρ ≤ -((X none).time : ℝ) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρsq : ρ ^ 2 < -((X none).time : ℝ) := by nlinarith
  have hnρ : (n : ℝ) * ρ ≤ c := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * n)).1 hρ1
    nlinarith
  refine isSmoothAt_of_eventually_chart_bounds X hconv (limitTimes_exists_gt htL) hρ
    (by have := noncollapseVolumeConstant_pos n; positivity : (0 : ℝ) <
      noncollapseVolumeConstant n * Real.exp (-B) * (ρ / 2) ^ n) ?_
  filter_upwards [hB, eventually_sub_sq_mem_times hS' X hbase hTt (sq_nonneg r),
    eventually_lt_of_lt_liminf hclt, hTt.eventually (eventually_lt_nhds
      (show ((X none).time : ℝ) < -ρ ^ 2 by linarith))] with k hN hk hkc hk2
  have hlow : ((X (some k)).time : ℝ) - r ^ 2 ∈ limitTimes (L'.toSmoothSeq.T k) :=
    (L'.pairs (some k)).subset hk.1
  have htk : ((X (some k)).time : ℝ) ∈ limitTimes (L'.toSmoothSeq.T k) :=
    (L'.pairs (some k)).subset (X (some k)).time.2
  have hslab : Icc (((X (some k)).time : ℝ) - r ^ 2) (X (some k)).time ⊆
      limitTimes (L'.toSmoothSeq.T k) :=
    (limitTimes_ordConnected _).out hlow htk
  have hcurv : ENNReal.ofReal ((n : ℝ) * ρ) < L'.rowRadius k (X (some k)) :=
    (ENNReal.ofReal_le_ofReal hnρ).trans_lt hkc
  have hwin : Icc (((X (some k)).time : ℝ) - ρ ^ 2) ((X (some k)).time + ρ ^ 2) ⊆
      limitTimes (L'.toSmoothSeq.T k) := by
    intro y hy
    have hρr2 : ρ ^ 2 ≤ r ^ 2 := by nlinarith
    refine ⟨by linarith [hy.2], ?_⟩
    exact (ENNReal.ofReal_le_ofReal (by linarith [hy.1])).trans_lt hlow.2
  exact L'.exists_rowRegularChart k (X (some k)) hρ (by linarith) hcurv hslab hwin hN

end RicciFlow.Bamler.Structure
