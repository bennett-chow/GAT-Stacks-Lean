/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowSlabLimitOnSelectionSplit
import RicciFlow.Bamler.Structure.LimitRowWindowRowChart
import RicciFlow.Bamler.Structure.LimitRowRegularStarParabolic

/-! # (Real) on a window of a limit over `(-S, 0]`: the row chart and the P-star step

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.5304 (`Lem_tdrrm`) and l.5277
(`Lem_conv_P_star`), in the setting l.4471–4480 with `I_∞ = (-S, 0]`.

The two children of `limitRowWindowChartRealizationOn_of_children`
(`LimitRowSlabLimitOnSelectionSplit.lean`) are proved here:

* `limitRowWindowRowChartOn` — (Real-1) `LimitRowWindowRowChartOnStatement`: the `some k`
  windows of `limitRowWindowOn` are the restricted slab pairs of the rows, so this is
  `LimitRow.exists_windowRegularChart` (`LimitRowWindowRowChart.lean`);
* `limitRowWindowParabolicNeighborhoodOn` — (Real-2)
  `LimitRowWindowParabolicNeighborhoodOnStatement`: the proof of
  `limitRowWindowParabolicNeighborhood` (`LimitRowRegularStarParabolic.lean`) on the window,
  with `T_m = -a < S` and the singleton-slice Wasserstein bound read over any time set of
  nonpositive times (`MetricFlowPair.exists_wassersteinOnePrimal_conjugate_kernel_lt_of_nonpos`);
* `limitRowWindowChartRealizationOn` — (Real) `LimitRowWindowChartRealizationOnStatement`.

No route through hstar (`NashRowStarCoverStatement'`), `NashTransferCoreStatement'` or its
consumers, `NashRowOriginalRadius*` or `Lem_tdrrm`(g).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-- With a singleton slice at the top time `0` of a pair whose times are all nonpositive, the
distinguished probabilities are the kernels of its point; against the kernels of any point their
transport cost is bounded below any earlier actual time `b` (the form of
`MetricFlowPair.exists_wassersteinOnePrimal_conjugate_kernel_lt` over any time set). -/
theorem MetricFlowPair.exists_wassersteinOnePrimal_conjugate_kernel_lt_of_nonpos {I : Set ℝ}
    (R : MetricFlowPair.{0} I) (hR0 : ∀ s ∈ R.times, s ≤ 0) (hsing : R.HasSingletonSlice 0)
    {H : ℝ≥0} (hH : R.flow.IsHConcentrated H) (t : R.times) (x : R.flow.Slice t)
    {b : ℝ} (hb : b ∈ R.times) (hbt : b < t) :
    ∃ A₀ : ℝ≥0, ∀ (s : ℝ) (hs : s ∈ R.times), s ≤ b → ∀ hst : (⟨s, hs⟩ : R.times) ≤ t,
      wassersteinOnePrimal (R.conjugate.probability ⟨s, hs⟩)
        (R.flow.kernelProbability ⟨s, hs⟩ t hst x) < A₀ := by
  obtain ⟨h0, hsub⟩ := hsing
  have ht0 : t ≤ (⟨0, h0⟩ : R.times) := by
    change (t : ℝ) ≤ 0
    exact hR0 t t.2
  let q : R.flow.Slice ⟨0, h0⟩ := Classical.choice (MetricFlowPair.nonempty_slice R ⟨0, h0⟩)
  have hconj (s : R.times) (hs0 : s ≤ ⟨0, h0⟩) :
      R.conjugate.probability s = R.flow.kernelProbability s ⟨0, h0⟩ hs0 q := by
    apply Subtype.ext
    have hdirac : (R.conjugate.probability ⟨0, h0⟩ : Measure (R.flow.Slice ⟨0, h0⟩)) =
        Measure.dirac q := by
      ext S hS
      by_cases hq : q ∈ S
      · have hSu : S = univ := eq_univ_of_forall fun y => Subsingleton.elim q y ▸ hq
        rw [hSu, measure_univ, measure_univ]
      · have hSe : S = ∅ := eq_empty_of_forall_notMem fun y hy => hq (Subsingleton.elim y q ▸ hy)
        rw [hSe, measure_empty, measure_empty]
    change _ = R.flow.kernel s ⟨0, h0⟩ hs0 q
    exact (R.conjugate.reproduction s ⟨0, h0⟩ hs0).trans
      ((congrArg (fun m => Measure.bind m (R.flow.kernel s ⟨0, h0⟩ hs0)) hdirac).trans
        (Measure.dirac_bind (ProbabilityTheory.Kernel.measurable _) q))
  have hbt' : (⟨b, hb⟩ : R.times) ≤ t := hbt.le
  have hfin := R.flow.kernelProbability_wassersteinOnePrimal_ne_top hH ⟨b, hb⟩ ⟨0, h0⟩ t
    (hbt'.trans ht0) hbt' q x
  refine ⟨(wassersteinOnePrimal (R.flow.kernelProbability ⟨b, hb⟩ ⟨0, h0⟩ (hbt'.trans ht0) q)
    (R.flow.kernelProbability ⟨b, hb⟩ t hbt' x)).toNNReal + 1, fun s hs hsb hst => ?_⟩
  rw [hconj ⟨s, hs⟩ (hst.trans ht0)]
  refine (R.flow.wassersteinOnePrimal_kernel_mono_of_terminal_times ⟨s, hs⟩ ⟨b, hb⟩ ⟨0, h0⟩ t
    hsb (hbt'.trans ht0) hbt' q x).trans_lt ?_
  rw [ENNReal.coe_add, ENNReal.coe_toNNReal hfin, ENNReal.coe_one]
  exact ENNReal.lt_add_right hfin one_ne_zero

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(Real-1) `LimitRowWindowRowChartOnStatement E`**: one regular chart of a window row. The
`some k` window of `limitRowWindowOn` is the restricted slab pair of the row `φ (k + M)`, so this
is `LimitRow.exists_windowRegularChart`. -/
theorem limitRowWindowRowChartOn : LimitRowWindowRowChartOnStatement E := by
  intro _ Y Z φ A R M a k z ρ B hρ hcurv hwin hstart hN
  exact (Z (φ (k + M))).exists_windowRegularChart a z ρ B hρ hcurv hwin hstart hN

/-- Two positive errors fit under a strict gap. -/
private theorem exists_error_budget_lt_on {A₀ A₁ : ℝ≥0} (hA : A₀ < A₁) :
    ∃ e : ℝ≥0, 0 < e ∧ (A₀ : ℝ≥0∞) + ((e : ℝ≥0∞) + e) < A₁ := by
  have hA' : (A₀ : ℝ≥0∞) < A₁ := by exact_mod_cast hA
  obtain ⟨c, hc, hAc⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hA'
  obtain ⟨d, hd, hAd⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hAc
  refine ⟨min c d, lt_min hc hd, ?_⟩
  calc
    _ ≤ (A₀ : ℝ≥0∞) + ((c : ℝ≥0∞) + d) := add_le_add le_rfl
      (add_le_add (by exact_mod_cast min_le_left c d)
        (by exact_mod_cast min_le_right c d))
    _ = ((A₀ : ℝ≥0∞) + c) + d := (add_assoc _ _ _).symm
    _ < (A₁ : ℝ≥0∞) := hAd

/-- **(Real-2) `LimitRowWindowParabolicNeighborhoodOnStatement E`** (`Lem_conv_P_star` on a
window of a limit over `(-S, 0]`; port of `limitRowWindowParabolicNeighborhood`). The P-star
depth is `T_m = -a < S`. The comparison time `s ∈ (a, t_∞)` is chosen after extracting
subsequences; the limit cost `d_{W₁}(ν^∞_s, ν_{x_∞; s})` is bounded uniformly below `t_∞`
through the singleton slice of the limit at `0`, and the row cost passes from the window to the
original row. -/
theorem limitRowWindowParabolicNeighborhoodOn :
    LimitRowWindowParabolicNeighborhoodOnStatement E := by
  intro _ Y X S _ φ R C hX a M hSa hS Z hconv
  have hta : a < ((Z none).time : ℝ) := (Z none).time.2.1.2.1
  have ht0 : ((Z none).time : ℝ) < 0 := (Z none).time.2.1.2.2
  set τ : ℝ := ((Z none).time : ℝ) with hτ
  have hRt : R.times = Ioc (-S) 0 := hX.2.1
  have hH : R.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) :=
    (hX.2.2.2.1 (Ioc (-S) 0) subset_rfl).concentrated
  let a₁ : ℝ := a + (τ - a) / 3
  let b₁ : ℝ := a + 2 * (τ - a) / 3
  have haa₁ : a < a₁ := by simp only [a₁]; linarith
  have hab₁ : a₁ < b₁ := by simp only [a₁, b₁]; linarith
  have hb₁τ : b₁ < τ := by simp only [b₁]; linarith
  have hR0 : ∀ s ∈ R.times, s ≤ 0 := fun s hs => (R.subset hs).2
  have hb₁R : b₁ ∈ R.times := by
    rw [hRt]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨A₀, hA₀⟩ := MetricFlowPair.exists_wassersteinOnePrimal_conjugate_kernel_lt_of_nonpos
    R hR0 hX.2.2.2.2.1 hH ⟨τ, (Z none).time.2.2⟩ (Z none).point hb₁R hb₁τ
  obtain ⟨e, he, hbudget⟩ := exists_error_budget_lt_on (lt_add_one A₀)
  refine ⟨A₀ + 1, ⟨-a, by linarith⟩, by change -a < S; linarith, ?_⟩
  by_contra hbad
  rw [not_eventually] at hbad
  have hwin : Icc a₁ b₁ ⊆ (limitRowWindowOn X φ R M a none).times ∩ Iio τ := by
    intro u hu
    have hu0 : u ≤ 0 := by linarith [hu.2]
    have huS : -S < u := by linarith [hu.1]
    refine ⟨⟨⟨⟨huS, hu0⟩, by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩,
      (show u < τ by linarith [hu.2])⟩
    change u ∈ R.times
    rw [hRt]
    exact ⟨huS, hu0⟩
  have hxc := ((MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).mp hconv).2 a₁ b₁
    hwin
  have hyc := hS.converges.conjugateFlowConvergesWithinOnCompacts a₁ b₁
    (fun u hu => (hwin hu).1)
  obtain ⟨ns, hns, hBn⟩ := extraction_of_frequently_atTop hbad
  obtain ⟨κ, hκ, Nx, hNx, hxstrict⟩ := hxc.exists_subsequence_ae_strict hns
  obtain ⟨ψ, hψ, Ny, hNy, hystrict⟩ := hyc.exists_subsequence_ae_strict (hns.comp hκ)
  obtain ⟨s, hs, hsbad⟩ := exists_mem_Ioo_notMem_of_volume_eq_zero
    (measure_union_null hNx hNy) hab₁
  have hsc : s ∈ Icc a₁ b₁ := Ioo_subset_Icc_self hs
  have hsA : s ∈ (Ioc (-S) 0 ∩ Ioo a 0) ∩ Icc a₁ b₁ := ⟨(hwin hsc).1.1, hsc⟩
  obtain ⟨hxmem, hxW⟩ := hxstrict s ⟨⟨hwin hsc, hsA⟩, fun h => hsbad (Or.inl h)⟩
  obtain ⟨hymem, hyW⟩ := hystrict s ⟨⟨(hwin hsc).1, hsA⟩, fun h => hsbad (Or.inr h)⟩
  have hepos : (0 : ℝ≥0∞) < e := by exact_mod_cast he
  obtain ⟨k, ⟨hxk, hyk⟩, hxek, hyek⟩ := (((hψ.tendsto_atTop.eventually hxmem).and hymem).and
    ((hψ.tendsto_atTop.eventually (hxW e hepos)).and (hyW e hepos))).exists
  apply hBn (κ (ψ k))
  intro hT ht hb
  set m := ns (κ (ψ k)) with hm
  set W := X (φ (m + M)) with hW
  have hsm : s < ((Z (some m)).time : ℝ) := hxk.1.2
  have htma : a < ((Z (some m)).time : ℝ) := (Z (some m)).time.2.1.2.1
  have htm0 : ((Z (some m)).time : ℝ) < 0 := (Z (some m)).time.2.1.2.2
  have hsS : s ∈ Icc W.shiftStart 0 := hxk.1.1.2
  have htmS : ((Z (some m)).time : ℝ) ∈ Icc W.shiftStart 0 := (Z (some m)).time.2.2
  have hsτ : s < τ := hsc.2.trans_lt hb₁τ
  have hs0 : s < 0 := hsτ.trans ht0
  have hlow : W.T - ((⟨-a, by linarith⟩ : ℝ≥0) : ℝ) ≤ W.T + s := by
    simp only
    linarith [hs.1]
  have hTs : W.T + s ∈ W.D.carrier := W.interval.out hb hT ⟨hlow, by linarith⟩
  let O := metricFlowOfRicciFlowOn W.interval W.flow W.kernel
  have h₁ : (⟨_, hb⟩ : W.D.carrier) ≤ ⟨_, hTs⟩ := hlow
  have h₂ : (⟨_, hTs⟩ : W.D.carrier) ≤ ⟨_, hT⟩ := show W.T + s ≤ W.T by linarith
  have h₃ : (⟨_, hTs⟩ : W.D.carrier) ≤ ⟨_, ht⟩ :=
    show W.T + s ≤ W.T + ((Z (some m)).time : ℝ) by linarith
  refine ⟨h₁.trans h₃, by simp only [NNReal.coe_zero, add_zero]; linarith, ?_⟩
  refine (O.wassersteinOnePrimal_kernel_mono_of_terminal_times ⟨_, hb⟩ ⟨_, hTs⟩ ⟨_, hT⟩ ⟨_, ht⟩
    h₁ h₂ h₃ W.p _).trans_lt ?_
  refine (W.original_wassersteinOnePrimal_le_slab hsS htmS hsm.le (Z (some m)).point hTs ht hT
    h₂ h₃).trans_lt ?_
  have hsR : s ∈ R.times := (hwin hsc).1.2
  have hsτ' : (⟨s, hsR⟩ : R.times) ≤ ⟨τ, (Z none).time.2.2⟩ := hsτ.le
  have hl := hA₀ s hsR hsc.2 hsτ'
  have he₁ := hyek hyk.1 (hwin hsc).1 hyk.2
  have he₂ := hxek hxk.1 (hwin hsc) hxk.2
  refine lt_of_le_of_lt ?_ hbudget
  exact (MetricFlow.wassersteinOnePrimal_le_add_map_costs_slices
    (limitRowWindowOn X φ R M a (some m)).flow (limitRowWindowOn X φ R M a none).flow
    ⟨s, hyk.1⟩ ⟨s, (hwin hsc).1⟩ _ _ (R.conjugate.probability ⟨s, hsR⟩)
    (R.flow.kernelProbability ⟨s, hsR⟩ ⟨τ, (Z none).time.2.2⟩ hsτ' (Z none).point)
    (((limitRowWindowCorrespondenceOn X φ R C M a).restrictTime
      inter_subset_left).isometry_embedding (some m) ⟨s, hyk.2.1⟩)
    (((limitRowWindowCorrespondenceOn X φ R C M a).restrictTime
      inter_subset_left).isometry_embedding none ⟨s, hyk.2.2⟩)).trans
    (add_le_add hl.le (add_le_add he₁ he₂))

/-- **(Real) `LimitRowWindowChartRealizationOnStatement E`**: chart realization of
Definition 9.20 on a window of a limit over `(-S, 0]`, from (Real-1) and (Real-2). -/
theorem limitRowWindowChartRealizationOn : LimitRowWindowChartRealizationOnStatement E :=
  limitRowWindowChartRealizationOn_of_children limitRowWindowRowChartOn
    limitRowWindowParabolicNeighborhoodOn

end RicciFlow.Bamler.Structure
