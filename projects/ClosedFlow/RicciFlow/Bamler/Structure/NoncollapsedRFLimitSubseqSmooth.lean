/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitStarCover
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSubseq
import RicciFlow.Bamler.Structure.Box211EpsRegularity
import RicciFlow.Bamler.Structure.RFLimitNashTransfer
import RicciFlow.Bamler.Structure.BoxThm24b
import RicciFlow.Bamler.MetricFlow.LocalLimitW1Convergence

/-! # `ℛ*(κ) ⊆ ℛ*`, closed over subsequence-level children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`.
`NoncollapsedRFLimitSubseqSmoothSubsetStatement` (`NoncollapsedRFLimitStarCover.lean`) is closed
by `noncollapsedRFLimitSubseqSmoothSubset_of_children` over the existing statements

* `NoncollapsedRFLimitSubseqStarCoverStatement` (Theorem 15.28(a) along a subsequence admitting
  `r̃_Rm`, `Lem_tdrrm`, l.4741–4761, l.5016);
* `NoncollapsedRFLimitPoleMassStatement` (`Lem_nu_Pstar_bound`, l.4668–4673);
* `Box210RowNashStatement` and `Box210IntrinsicConvergenceStatement` (`Thm_NN_in_limit` (a),
  l.5251, under the null condition for the `𝒮*` of the sequence considered);
* `LimitNashSmallScaleRegularStatement` (l.624, `Thm_NN_in_limit` (c)),

all applied only to SUBSEQUENCE limits `(L.subseq φ).subseq ψ` (`NoncollapsedRFLimitSubseq.lean`).

## The argument

Let `z ∈ ℛ*(κ)`. Then `z ∈ ℛ` (Lemma 9.23 chart export). Fix `r` with `𝒩_z(r²) ≥ -ε/2`, a
quantity of the limit alone, and points `x_k → z` within `𝔉` along the whole sequence. For every
subsequence `φ`, Theorem 15.28(a) gives a further `ψ` and a cover of `𝒮*(φ ∘ ψ)` at the time
`t(z) - r²`; with the pole-mass bound it is a set of measure zero (Theorem 15.28(b), the glue
`isMeasureZeroSubset_of_setCovers`), so Theorem 15.45(a) along `φ ∘ ψ` gives
`𝒩_{x_{φ ψ i}}(r²) → 𝒩_z(r²)`, hence eventually `> -ε`. By the subsequence principle
(`eventually_of_forall_strictMono_exists`) this holds along the whole sequence; Bamler I's
ε-regularity then gives uniform charts at the fixed scale, and `z ∈ ℛ*` (as in
`box211EpsRegularity_of_children`, Cl_rrm_RRstar_conv (a), l.4772).

## Non-circularity

No statement about `𝒮*` or `ℛ*` of the ORIGINAL sequence is used: Theorem 15.28 and Theorem
15.45(a) are applied only to `(L.subseq φ).subseq ψ`. `Box210NullEveryStatement`, box #6,
`RFLimitNashTransferStatement` and `NoncollapsedRFLimitStarCoverStatement` are not used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open scoped Topology ENNReal NNReal
universe u v

/-- **The subsequence principle**: if every subsequence of `ℕ` has a further subsequence along
which `p` eventually holds, then `p` eventually holds. -/
theorem Filter.eventually_of_forall_strictMono_exists {p : ℕ → Prop}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᶠ i in atTop, p (φ (ψ i))) :
    ∀ᶠ k in atTop, p k := by
  by_contra hne
  rw [Filter.not_eventually] at hne
  obtain ⟨φ, hφ, hφp⟩ := Filter.extraction_of_frequently_atTop hne
  obtain ⟨ψ, -, hev⟩ := h φ hφ
  obtain ⟨i, hi⟩ := hev.exists
  exact hφp (ψ i) hi

namespace Bamler.MetricFlow.Correspondence

/-- Point convergence within a correspondence is invariant under heterogeneously equal families,
correspondences, times and points. -/
theorem PointConvergesWithin.of_heq {I₁ I₂ : Option ℕ → Set ℝ}
    {F₁ : ∀ o, MetricFlow.{u} (I₁ o)} {F₂ : ∀ o, MetricFlow.{u} (I₂ o)} {A : Set ℝ}
    {C₁ : Correspondence.{u, v} F₁ A} {C₂ : Correspondence.{u, v} F₂ A}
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

end Bamler.MetricFlow.Correspondence

namespace RicciFlow.Bamler.Structure

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}

namespace NoncollapsedRFLimit

variable (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (κ : ℕ → ℕ) (hκ : StrictMono κ)

/-- **The points along `κ`**: the limit point, and at `i` the `κ i`-th point. -/
def subseqPoint (X : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).flow.SpaceTime) :
    ∀ o, (pairFamily (L.subseq κ hκ).toSmoothSeq Tinf (L.subseq κ hκ).limit o).flow.SpaceTime
  | none => X none
  | some i => X (some (κ i))

/-- **Point convergence passes to the subsequence limit** `L.subseq κ hκ`. -/
theorem pointConvergesWithin_subseq
    (X : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).flow.SpaceTime)
    (hX : L.C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) ∅) :
    (L.subseq κ hκ).C.PointConvergesWithin (fun o => (L.subseqPoint κ hκ X o).time)
      (fun o => (L.subseqPoint κ hκ X o).point) ∅ := by
  refine Correspondence.PointConvergesWithin.of_heq
    (pairFamily_comp_times_eq L.toSmoothSeq κ Tinf L.limit)
    (pairFamily_comp_flow_heq L.toSmoothSeq κ Tinf L.limit) (L.subseq_C_heq κ hκ)
    (T₂ := fun o => (X (o.map κ)).time) (x₂ := fun o => (X (o.map κ)).point) ?_ ?_
    (hX.comp_strictMono hκ)
  · refine Function.hfunext rfl fun o o' h => ?_
    obtain rfl := eq_of_heq h
    cases o <;> rfl
  · refine Function.hfunext rfl fun o o' h => ?_
    obtain rfl := eq_of_heq h
    cases o <;> rfl

end NoncollapsedRFLimit

/-- **`ℛ*(κ) ⊆ ℛ*`, closed over subsequence-level children.** -/
theorem noncollapsedRFLimitSubseqSmoothSubset_of_children
    (hcov : NoncollapsedRFLimitSubseqStarCoverStatement)
    (hmass : NoncollapsedRFLimitPoleMassStatement)
    (hrow : Box210RowNashStatement) (hlim : Box210IntrinsicConvergenceStatement)
    (hsmall : ∀ (n : ℕ) [NeZero n], LimitNashSmallScaleRegularStatement n) :
    NoncollapsedRFLimitSubseqSmoothSubsetStatement := by
  intro n _ Y₀ τ₀ Tinf L hS hIn κ hκ z hz
  have htL : (z.time : ℝ) ∈ limitTimes Tinf := L.limit.subset z.time.2
  -- `z ∈ ℛ`, from smoothness along `κ` (Lemma 9.23 chart export, applied to the subsequence).
  have hzreg : z ∈ L.flow.regularPart :=
    (lemma923_chart_uniform_bounded (L.toSetting_subseq κ hκ (empty_subset _)) _ _ _ z hz
      (limitTimes_exists_gt htL)).1
  obtain ⟨ε, hε, -, hmod⟩ :=
    exists_entropy_regularity_scale_model.{0} (E := EuclideanSpace ℝ (Fin n))
  -- A scale `r` with `𝒩_z(r²) ≥ -ε/2` (a quantity of the limit alone).
  obtain ⟨s, hs, hst⟩ := L.pairs_index_leftOpen none _ htL
  have hs' : s ∈ L.limit.times := L.fullyDefined hs
  obtain ⟨τ, hτ, hτδ, hτN⟩ := hsmall n L z hzreg (ε / 2) (half_pos hε) _ (sub_pos.2 hst)
  let r : ℝ := Real.sqrt τ
  have hr : 0 < r := Real.sqrt_pos.2 hτ
  have hr2 : r ^ 2 = τ := Real.sq_sqrt hτ.le
  have hbase : (z.time : ℝ) - r ^ 2 ∈ L.limit.times :=
    L.ordConnected.out hs' z.time.2 ⟨by rw [hr2]; linarith, by rw [hr2]; linarith⟩
  have hlt : -ε < L.nash z.time z.point (r ^ 2) := by
    rw [hr2]
    linarith
  -- Points `x_k → z` within `𝔉` along the whole sequence.
  obtain ⟨X, rfl, hconv, -⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun k => hS.fullyDefined (some k))
    (fun k => (L.pairs_nontrivial (some k)).nonempty) hS.hConcentrated z
  -- Along every subsequence, a further subsequence with eventually `𝒩_{x_k}(r²) > -ε`.
  have hsubN : ∀ᶠ k in atTop, -ε < limitPointedNash
      (pairFamily L.toSmoothSeq Tinf L.limit (some k)).flow n (X (some k)) (r ^ 2) := by
    refine Filter.eventually_of_forall_strictMono_exists fun φ hφ => ?_
    let L' := L.subseq φ hφ
    have hS1 := L'.toSetting (empty_subset L'.J)
    have hIn1 := L'.pairs_nontrivial
    obtain ⟨ψ, hψ, hcover⟩ := hcov L' hS1 hIn1 ⟨_, hbase⟩
    rw [← L'.smoothSet_subseq_toSetting ψ hψ hS1 hIn1] at hcover
    have hnull := isMeasureZeroSubset_of_setCovers L'.flow L'.limit.conjugate L'.ordConnected _
      ⟨_, hbase⟩ (hmass L' ⟨_, hbase⟩) hcover
    let L'' := L'.subseq ψ hψ
    let X'' := L'.subseqPoint ψ hψ (L.subseqPoint φ hφ X)
    have hX'' := L'.pointConvergesWithin_subseq ψ hψ _
      (L.pointConvergesWithin_subseq φ hφ X hconv)
    have hT := hlim L'' (L''.toSetting (empty_subset _)) L''.pairs_nontrivial
      (fun o => (X'' o).time) (fun o => (X'' o).point) hX'' (r ^ 2) (pow_pos hr 2) hbase
      (hnull (X none).time (sub_lt_self _ (pow_pos hr 2)) (X none).point)
    exact ⟨ψ, hψ, hT.eventually (lt_mem_nhds hlt)⟩
  -- Bamler I ε-regularity at the fixed scale, along the whole sequence.
  have hTt : Tendsto (fun k => ((X (some k)).time : ℝ)) atTop (𝓝 ((X none).time : ℝ)) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  have ht0 : ((X none).time : ℝ) < 0 := htL.1
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  let ρ : ℝ := min (ε * r / (2 * n)) (min r (min 1 (-((X none).time : ℝ) / 2)))
  have hρ : 0 < ρ := lt_min (by positivity) (lt_min hr (lt_min one_pos (by linarith)))
  have hρ1 : ρ ≤ ε * r / (2 * n) := min_le_left _ _
  have hρr : ρ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ3 : ρ ≤ -((X none).time : ℝ) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρsq : ρ ^ 2 < -((X none).time : ℝ) := by nlinarith
  have hnρ : (n : ℝ) * ρ < ε * r := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * n)).1 hρ1
    nlinarith [mul_pos hε hr]
  refine isSmoothAt_of_eventually_chart_bounds X hconv (limitTimes_exists_gt htL) hρ
    (by have := noncollapseVolumeConstant_pos n; positivity : (0 : ℝ) <
      noncollapseVolumeConstant n * Real.exp (-ε) * (ρ / 2) ^ n) ?_
  filter_upwards [eventually_sub_sq_mem_times hS X hbase hTt (sq_nonneg r), hsubN,
    hTt.eventually (eventually_lt_nhds
      (show ((X none).time : ℝ) < -ρ ^ 2 by linarith))] with k hk hkN hk2
  have hrowk := hrow L k (X (some k)) (r ^ 2) (pow_pos hr 2) hk.1 hk.2
  have hlow : ((X (some k)).time : ℝ) - r ^ 2 ∈ limitTimes (L.toSmoothSeq.T k) :=
    (L.pairs (some k)).subset hk.1
  have htk : ((X (some k)).time : ℝ) ∈ limitTimes (L.toSmoothSeq.T k) :=
    (L.pairs (some k)).subset (X (some k)).time.2
  have hslab : Icc (((X (some k)).time : ℝ) - r ^ 2) (X (some k)).time ⊆
      limitTimes (L.toSmoothSeq.T k) :=
    (limitTimes_ordConnected _).out hlow htk
  have hNk : -ε ≤ pointedNashEntropy (L.g k) (L.K k) (((X (some k)).time : ℝ) - r ^ 2)
      (X (some k)).time (L.rowPoint k (X (some k))) := by
    have := hkN.le
    rw [hrowk] at this
    exact this
  have hrad : ENNReal.ofReal (ε * r) ≤ L.rowRadius k (X (some k)) :=
    hmod (L.toSmoothSeq.M k) (L.rowTimeInterval k) (L.rowSolution k)
      (limitTimes_ordConnected _) interior_subset (L.toSmoothSeq.isRicciFlowOn k) (L.K k)
      (L.toSmoothSeq.isKernel k) _ _ r hr hslab hNk
  have hcurv : ENNReal.ofReal ((n : ℝ) * ρ) < L.rowRadius k (X (some k)) :=
    ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hε hr)).2 hnρ).trans_le hrad
  have hwin : Icc (((X (some k)).time : ℝ) - ρ ^ 2) ((X (some k)).time + ρ ^ 2) ⊆
      limitTimes (L.toSmoothSeq.T k) := by
    intro y hy
    have hρr2 : ρ ^ 2 ≤ r ^ 2 := by nlinarith
    refine ⟨by linarith [hy.2], ?_⟩
    exact (ENNReal.ofReal_le_ofReal (by linarith [hy.1])).trans_lt hlow.2
  exact L.exists_rowRegularChart k (X (some k)) hρ (by linarith) hcurv hslab hwin hNk

end RicciFlow.Bamler.Structure
