/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRegularSubsetStar
import RicciFlow.Bamler.Structure.OriginalParabolicEntropy
import RicciFlow.Bamler.MetricFlow.OriginalNoncollapseChart
import RicciFlow.Bamler.MetricFlow.ModelChangeTransport
import RicciFlow.Bamler.MetricFlow.FlowIsometryRegularChart
import RicciFlow.Bamler.MetricFlow.RegularChartTimeLift
import RicciFlow.Bamler.MetricFlow.ConjugateSupportFlowIsometry
import RicciFlow.Bamler.MetricFlow.SupportParabolicNeighborhood
import RicciFlow.Bamler.MetricFlow.PointConvergenceNeighborhood
import RicciFlow.Bamler.MetricFlow.PairTerminalPointConvergence
import RicciFlow.Bamler.MetricFlow.TerminalSupportPoint
import RicciFlow.Bamler.MetricFlow.KernelTransportFinite

/-! # Chart realization of Definition 9.20 from a radius floor (child 2 of `R ⊆ R*`)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.5304 (`Lem_tdrrm`) and l.5277
(`Lem_conv_P_star`, `Prop_NN_variation_bound`); Bamler II, Definition 9.20; Bamler I,
Theorem 6.1. This proves `NoncollapsedChartRealizationStatement E`
(`NoncollapsedRegularSubsetStar.lean`) with no further children. The proof is the
`T_∞ = ∞` limit-row proof (`LimitRowRegularStarChart.lean`, `LimitRowWindowRowChart.lean`)
specialized to the unshifted rows of an `𝔽`-limit.

* `ClosedPointedRicciSequence.exists_rowRegularChart`: at a row point with curvature radius
  `> n ρ`, a two-sided window `[t - ρ², t + ρ²] ⊆ (c, d)`, `[c, d]` in the row domain, and a
  Nash floor `-B` at scale `ρ²`, the row pair carries a regular chart with the bounds of
  Definition 9.20 at scale `ρ` and volume constant `c_n e^{-B} (ρ/2)^n`. The chart is the
  original chart on `(c, d)` read in `ℝ^{dim E}`, carried through the model change and the
  full-support identification of the conjugate heat kernel of the pole.
* `NoncollapsedFLimit.eventually_mem_rowFlow_parabolicNeighborhood` (`Lem_conv_P_star`):
  row points converging within the correspondence eventually lie in one P-star neighborhood
  `P*(x_i, T; A, -Tm, 0)` of the poles in the original rows. The poles converge to the
  singleton final slice (`pointConvergesWithin_of_singleton_terminal`), and the general
  comparison `eventually_mem_parabolicNeighborhood_of_pointConverges_of_eventually_time_le`
  applies.
* `noncollapsedChartRealization`: the scale `ρ` is chosen below the radius `liminf`, below
  the waiting-time budget, and with `[t(x) - ρ², t(x) + ρ²]` strictly inside `(s₁, T)`, `s₁`
  a time eventually in every row domain below `t(x)`; the Nash floor at the row points is
  `pointedNashEntropy_ge_of_original_parabolicNeighborhood` from the noncollapsing at the
  poles. Here `t(x) < T` gives the two-sided window.
* `noncollapsedRegularSubsetStar_of_radiusTransfer`: `R ⊆ R*` below the final time over
  child 1 alone.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic RicciFlow.Geometry.ModelChange
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume RicciFlow.Analysis.Heat.Evolving
open scoped Topology ENNReal NNReal Manifold
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The parabolic bound radius can only grow when the time domain shrinks. -/
private theorem parabolicBoundRadius_anti_domain' {X : Type*} {d : ℝ → X → X → ℝ≥0∞}
    {F : ℝ → X → ℝ} {I J : Set ℝ} (hJI : J ⊆ I) (x : X) (t : ℝ) :
    parabolicBoundRadius d F I x t ≤ parabolicBoundRadius d F J x t :=
  iSup₂_le fun r hr => le_iSup₂_of_le
    (f := fun r (_ : IsParabolicBoundRadius d F J x t r) => ENNReal.ofReal r) r
    ⟨hr.1, fun s hs => hr.2 s (hJI hs)⟩ le_rfl

namespace ClosedPointedRicciSequence

/-- The row read in `ℝ^{dim E}` on a smaller time domain has curvature radius at least that
of the row. -/
theorem curvatureRadius_le_modelChanged (S : ClosedPointedRicciSequence.{u} E) (m : ℕ)
    {D' : RealTimeInterval} (hD : D'.carrier ⊆ S.domain m) (x : S.M m) (t : ℝ) :
    curvatureRadius (S.solution m) x t ≤
      curvatureRadius (modelChangedSolution
        ({ base := (S.solution m).base } : SolutionOn (I := 𝓘(ℝ, E)) (M := S.M m) D'))
        (x : ModelChanged E (S.M m)) t := by
  rw [curvatureRadius_modelChanged]
  unfold curvatureRadius
  exact parabolicBoundRadius_anti_domain' hD _ _

variable [NeZero (Module.finrank ℝ E)]

/-- **One regular chart of a row.** At a point `z` of the `m`-th row pair, a curvature radius
`> n ρ`, a two-sided window `[t - ρ², t + ρ²] ⊆ (c, d)` with `[c, d]` in the row domain, and a
Nash floor `-B` at scale `ρ²` give a regular chart of the row pair through `z` with the bounds
of Definition 9.20 at scale `ρ` and volume constant `c_n e^{-B} (ρ/2)^n`. -/
theorem exists_rowRegularChart (S : ClosedPointedRicciSequence.{u} E) (m : ℕ)
    (z : (S.pair m).flow.SpaceTime) (ρ B c d : ℝ) (hρ : 0 < ρ) (hcd : c < d)
    (hsub : Icc c d ⊆ S.domain m)
    (hcurv : ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * ρ) <
      curvatureRadius (S.solution m) (z.point.val : S.M m) z.time)
    (hwin : Icc ((z.time : ℝ) - ρ ^ 2) (z.time + ρ ^ 2) ⊆ Ioo c d)
    (hN : -B ≤ pointedNashEntropy (S.metric m) (S.kernel m) (z.time - ρ ^ 2) z.time
      (z.point.val : S.M m)) :
    ∃ (ψ : (S.pair m).flow.RegularChart) (y : ψ.Carrier) (ht : (z.time : ℝ) ∈ ψ.times),
      ψ.toSpaceTime (y, ⟨_, ht⟩) = z ∧
      (ψ.toChartFlow y z.time).Bounds ρ (noncollapseVolumeConstant (Module.finrank ℝ E) *
        Real.exp (-B) * (ρ / 2) ^ Module.finrank ℝ E) ∧
      Icc ((z.time : ℝ) - ρ ^ 2) (z.time + ρ ^ 2) ⊆ ψ.openTimes := by
  have hρ2 : 0 < ρ ^ 2 := pow_pos hρ 2
  have htmem : (z.time : ℝ) ∈ Icc ((z.time : ℝ) - ρ ^ 2) (z.time + ρ ^ 2) :=
    ⟨by linarith, by linarith⟩
  let J' : Set ℝ := Ioo c d
  have hJ'o : IsOpen J' := isOpen_Ioo
  have hJ'c : OrdConnected J' := ordConnected_Ioo
  have hJ's : J' ⊆ S.domain m := Ioo_subset_Icc_self.trans hsub
  have hJ'l : ∀ r ∈ J', ∃ s ∈ J', s < r := by
    intro r hr
    exact ⟨(c + r) / 2, ⟨by linarith [hr.1], by linarith [hr.1, hr.2]⟩, by linarith [hr.1]⟩
  have htJ : (z.time : ℝ) ∈ J' := hwin htmem
  let D' : RealTimeInterval :=
    { carrier := J'
      regular := J'
      initial := z.time
      initial_mem := htJ
      regular_subset := subset_rfl
      regular_isOpen := hJ'o
      regular_mem_nhds := fun h => hJ'o.mem_nhds h }
  let S₀ : SolutionOn (I := 𝓘(ℝ, E)) (M := S.M m) D' := { base := (S.solution m).base }
  let S' := modelChangedSolution S₀
  have hflowI := (S.isRicciFlowOn m).mono hsub
  have hflowE := (S.isRicciFlowOn m).mono hJ's
  have hKE := (S.isKernel m).mono hJ's
  have hflowR : RicciFlow.Geometry.Flow.IsRicciFlowOn S'.base.metric J' :=
    (isRicciFlowOn_modelChanged hcd hflowI).mono Ioo_subset_Icc_self
  have hKR : IsEvolvingHeatKernelOn S'.base.metric J'
      (S.kernel m : KernelFunction (ModelChanged E (S.M m))) :=
    (isEvolvingHeatKernelOn_modelChanged ((S.isKernel m).mono hsub)
      hflowI.metric_local_extension).mono Ioo_subset_Icc_self
  have hrad : ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * ρ) <
      curvatureRadius S' (z.point.val : ModelChanged E (S.M m)) z.time :=
    hcurv.trans_le (S.curvatureRadius_le_modelChanged m (D' := D') hJ's _ _)
  have hNR : -B ≤ pointedNashEntropy S'.base.metric
      (S.kernel m : KernelFunction (ModelChanged E (S.M m))) (z.time - ρ ^ 2) z.time
      (z.point.val : ModelChanged E (S.M m)) :=
    le_of_le_of_eq hN (pointedNashEntropy_modelChanged (S.metric m) (S.kernel m) _ _ _).symm
  have hv := regularChartOfRicciFlowOn_bounds_of_entropy_curvatureRadius S' hJ'c
    interior_subset hJ'l hflowR hKR (z.point.val : ModelChanged E (S.M m)) hρ (τ := ρ ^ 2)
    (by nlinarith) (fun r hr => hwin ⟨hr.1, by linarith [hr.2]⟩) hrad hwin hNR
  have hT : IsGreatest (S.domain m) S.time := S.isGreatest m
  let O := metricFlowOfRicciFlowOn (S.ordConnected m) (S.isRicciFlowOn m) (S.isKernel m)
  let ν := O.conjugateHeatKernelOfGreatest hT (S.pole m)
  have hdT : d ≤ S.time := hT.2 (hsub ⟨hcd.le, le_rfl⟩)
  have hfull : ∀ r : J', (ν.probability ⟨r, hJ's r.2⟩ :
      Measure (O.Slice ⟨r, hJ's r.2⟩)).support = univ := by
    intro r
    have hrT : (⟨r, hJ's r.2⟩ : S.domain m) < ⟨S.time, hT.1⟩ :=
      show (r : ℝ) < S.time from r.2.2.trans_le hdT
    rw [MetricFlow.ConjugateHeatFlow.support_eq_sliceSupport _ _ _ ⟨S.time, hT.1⟩ hrT]
    unfold O metricFlowOfRicciFlowOn
    exact sliceSupport_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ _ _ _ _ hrT
  let iso : FlowIsometry (metricFlowOfRicciFlowOn hJ'c hflowR hKR)
      ((S.pair m).flow.restrict hJ's) :=
    (modelChangeFlowIsometry hJ'c hflowE hKE hflowR hKR).trans
      (ofConjugateHeatFlowSupportFlowIsometry ν hJ's hfull).symm
  have hopen : IsOpen (Subtype.val ⁻¹' J' : Set (S.domain m)) :=
    hJ'o.preimage continuous_subtype_val
  have hleft : ∀ r : J', IsLeftAccumulationTime J' r := by
    intro r
    apply MetricFlow.isLeftAccumulationTime_of_ordConnected hJ'c r
    obtain ⟨s, hs, hsr⟩ := hJ'l r r.2
    exact ⟨⟨s, hs⟩, hsr⟩
  let ψ : (S.pair m).flow.RegularChart :=
    ((regularChartOfRicciFlowOn hJ'c hJ'l hflowR hKR).mapFlowIsometry iso
      ).liftTimeRestrictionOfLeftAccumulation hopen hleft
  refine ⟨ψ, (z.point.val : ModelChanged E (S.M m)), htJ, ?_, hv.2.1, ?_⟩
  · rfl
  · intro r hr
    exact ⟨hwin hr, mem_nhdsWithin_of_mem_nhds (hJ'o.mem_nhds (hwin hr))⟩

end ClosedPointedRicciSequence

variable [NeZero (Module.finrank ℝ E)]

/-- A finite extended real lies below some real bound. -/
private theorem exists_nnreal_gt' {w : ℝ≥0∞} (h : w ≠ ⊤) : ∃ A : ℝ≥0, w < A := by
  refine ⟨w.toNNReal + 1, ?_⟩
  rw [ENNReal.coe_add, ENNReal.coe_toNNReal h, ENNReal.coe_one]
  exact ENNReal.lt_add_right h one_ne_zero

/-- Point convergence within a retained set gives point convergence within `∅`. -/
private theorem pointConvergesWithin_empty'
    {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A J : Set ℝ}
    {C : Correspondence.{u, u} F A} {T : ∀ o, I o} {x : ∀ o, (F o).Slice (T o)}
    (h : C.PointConvergesWithin T x J) : C.PointConvergesWithin T x ∅ := by
  refine ⟨h.1, fun a b hab => ?_⟩
  obtain ⟨_, _, E, hE, hgood, hvol, hW⟩ := h.2 a b hab
  refine ⟨by simp, .of_forall (fun _ => by simp), E, hE, ?_, hvol, hW⟩
  exact hgood.mono fun _ hn => ⟨by simp, hn.2⟩

/-- Every terminal point of a row pair is the pole. -/
theorem ClosedPointedRicciSequence.pair_terminal_val (S : ClosedPointedRicciSequence.{u} E)
    (m : ℕ) (y : (S.pair m).flow.Slice ⟨S.time, (S.isGreatest m).1⟩) :
    (y.val : S.M m) = S.pole m :=
  ofConjugateHeatFlowSupport_terminal_val
    (F := metricFlowOfRicciFlowOn (S.ordConnected m) (S.isRicciFlowOn m) (S.isKernel m))
    (S.isGreatest m) (S.pole m) y

namespace NoncollapsedFLimit

variable {S : ClosedPointedRicciSequence.{u} E}

/-- `T` is the greatest actual time of every member of the family. -/
theorem isGreatest_times (L : NoncollapsedFLimit S) (o : Option ℕ) :
    IsGreatest (L.pairs o).times S.time := by
  have heq : (L.pairs o).times = o.elim L.times (fun k => S.domain (L.subsequence k)) :=
    (L.pairs o).subset.antisymm (L.setting.fullyDefined o)
  rw [heq]
  cases o with
  | none => exact L.times_greatest
  | some k => exact S.isGreatest (L.subsequence k)

/-- The original metric flow of the `k`-th row of an `𝔽`-limit. -/
abbrev rowFlow (L : NoncollapsedFLimit S) (k : ℕ) :
    MetricFlow.{u} (S.domain (L.subsequence k)) :=
  metricFlowOfRicciFlowOn (S.ordConnected _) (S.isRicciFlowOn _) (S.isKernel _)

/-- **`Lem_conv_P_star` for an `𝔽`-limit.** Row points converging within the
correspondence lie, for large `k`, in one P-star neighborhood `P*(x_i, T; A, -Tm, 0)` of the
poles in the original rows, for every `Tm` with `T - Tm` a limit time below `t(x)` that is
eventually a row time. -/
theorem eventually_mem_rowFlow_parabolicNeighborhood (L : NoncollapsedFLimit S)
    (X : ∀ o, (L.pairs o).flow.SpaceTime)
    (hconv : L.correspondence.PointConvergesWithin (fun o => (X o).time)
      (fun o => (X o).point) {S.time})
    (Tm : ℝ≥0) (hbase : S.time - Tm ∈ (L.pairs none).times)
    (hbelow : S.time - Tm < (X none).time)
    (hrows : ∀ᶠ k in atTop, S.time - Tm ∈ S.domain (L.subsequence k)) :
    ∃ A : ℝ≥0, ∀ᶠ k in atTop, ∃ hb : S.time - Tm ∈ S.domain (L.subsequence k),
      (⟨(X (some k)).time, L.rowPoint k (X (some k))⟩ : (L.rowFlow k).SpaceTime) ∈
        (L.rowFlow k).parabolicNeighborhood ⟨⟨S.time, (S.isGreatest _).1⟩, S.pole _⟩
          A Tm 0 hb := by
  have hT := L.isGreatest_times
  let pt : ∀ o, (L.pairs o).flow.Slice ⟨S.time, (hT o).1⟩ := fun o =>
    Classical.choice (MetricFlowPair.nonempty_slice (L.pairs o) ⟨S.time, (hT o).1⟩)
  let x : ∀ o, (L.pairs o).flow.SpaceTime := fun o => ⟨⟨S.time, (hT o).1⟩, pt o⟩
  have hval : ∀ k, ((pt (some k)).val : S.M (L.subsequence k)) = S.pole _ := fun k =>
    S.pair_terminal_val (L.subsequence k) (pt (some k))
  have hsub : ∀ o, Subsingleton ((L.pairs o).flow.Slice ⟨S.time, (hT o).1⟩) := by
    intro o
    cases o with
    | none =>
      obtain ⟨_, h⟩ := L.singleton
      exact h
    | some k =>
      exact ⟨fun a b => Subtype.ext ((S.pair_terminal_val (L.subsequence k) a).trans
        (S.pair_terminal_val (L.subsequence k) b).symm)⟩
  have hx : L.correspondence.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point)
      ∅ :=
    (L.setting.converges.mono (empty_subset _)).pointConvergesWithin_of_singleton_terminal
      hT hsub pt
  have hy := pointConvergesWithin_empty' hconv
  have hTx : ((X none).time : ℝ) ≤ S.time := (hT none).2 (X none).time.2
  let q : ℝ := (S.time - Tm + (X none).time) / 2
  have hqT : 0 ≤ S.time - q := by simp only [q]; linarith [Tm.coe_nonneg]
  let m₀ : ℝ≥0 := (S.time - q).toNNReal
  have hm₀ : (m₀ : ℝ) = S.time - q := Real.coe_toNNReal _ hqT
  have hm : m₀ < Tm := by
    rw [← NNReal.coe_lt_coe, hm₀]
    simp only [q]
    linarith
  have hbase₀ : ((x none).time : ℝ) - m₀ ∈ (L.pairs none).times := by
    change S.time - (m₀ : ℝ) ∈ _
    rw [hm₀]
    exact (L.ordConnected none).out hbase (X none).time.2
      ⟨by simp only [q]; linarith, by simp only [q]; linarith⟩
  have hle : (⟨_, hbase₀⟩ : (L.pairs none).times) ≤ (X none).time := by
    change S.time - (m₀ : ℝ) ≤ (X none).time
    rw [hm₀]
    simp only [q]
    linarith
  have hfin := (L.pairs none).flow.kernelProbability_wassersteinOnePrimal_ne_top
    (L.setting.hConcentrated none) ⟨_, hbase₀⟩ (x none).time (X none).time
    (sub_le_self _ m₀.coe_nonneg) hle (x none).point (X none).point
  obtain ⟨A₀, hA₀⟩ := exists_nnreal_gt' hfin
  have hmem : X none ∈ (L.pairs none).flow.parabolicNeighborhood (x none) A₀ m₀ 0 hbase₀ :=
    ⟨hle, show ((X none).time : ℝ) ≤ S.time + ((0 : ℝ≥0) : ℝ) by simpa using hTx, hA₀⟩
  have hev :=
    Correspondence.eventually_mem_parabolicNeighborhood_of_pointConverges_of_eventually_time_le
    (fun a b hab => (L.setting.converges a b (fun t ht => (L.pairs none).subset (hab ht))).1)
    (L.ordConnected none) x X hx hy (lt_add_one A₀) hm hbase₀ hbase (p₀ := 0) (p₁ := 0)
    hrows (Eventually.of_forall fun n =>
      show ((X (some n)).time : ℝ) ≤ S.time + ((0 : ℝ≥0) : ℝ) by
        simpa using (hT (some n)).2 (X (some n)).time.2)
    hmem
  refine ⟨A₀ + 1, hev.mono fun k hk => ?_⟩
  obtain ⟨hb, hk⟩ := hk
  refine ⟨hb, ?_⟩
  have h2 := (mem_parabolicNeighborhood_ofConjugateHeatFlowSupport_iff
    (F := L.rowFlow k) ((L.rowFlow k).conjugateHeatKernelOfGreatest (S.isGreatest _) (S.pole _))
    (x (some k)) (X (some k)) _ _ _ hb).mp hk
  have key : ∀ v : S.M (L.subsequence k), v = S.pole _ →
      (⟨(X (some k)).time, L.rowPoint k (X (some k))⟩ : (L.rowFlow k).SpaceTime) ∈
        (L.rowFlow k).parabolicNeighborhood ⟨⟨S.time, (S.isGreatest _).1⟩, v⟩ (A₀ + 1) Tm 0 hb →
      (⟨(X (some k)).time, L.rowPoint k (X (some k))⟩ : (L.rowFlow k).SpaceTime) ∈
        (L.rowFlow k).parabolicNeighborhood ⟨⟨S.time, (S.isGreatest _).1⟩, S.pole _⟩
          (A₀ + 1) Tm 0 hb := by
    rintro v rfl h
    exact h
  exact key _ (hval k) h2

end NoncollapsedFLimit

/-- A positive `liminf` gives one scale below it and below the two time margins. -/
private theorem exists_scale_of_liminf_pos' {f : ℕ → ℝ≥0∞}
    (hf : 0 < liminf f atTop) {n : ℕ} (hn : 0 < n)
    {a t T δ : ℝ} (hat : a < t) (htT : t < T) (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ^ 2 ≤ δ ∧ a < t - ρ ^ 2 ∧ t + ρ ^ 2 < T ∧
      ∀ᶠ k in atTop, ENNReal.ofReal ((n : ℝ) * ρ) < f k := by
  obtain ⟨c, _, hc, hcf⟩ := ENNReal.lt_iff_exists_real_btwn.mp hf
  have hcpos : 0 < c := ENNReal.ofReal_pos.mp hc
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  let ρ := min (c / (2 * n))
    (min (Real.sqrt δ / 2) (min (Real.sqrt (t - a) / 2) (Real.sqrt (T - t) / 2)))
  have hρ : 0 < ρ := lt_min (div_pos hcpos (by positivity))
    (lt_min (half_pos (Real.sqrt_pos.mpr hδ))
      (lt_min (half_pos (Real.sqrt_pos.mpr (sub_pos.mpr hat)))
        (half_pos (Real.sqrt_pos.mpr (sub_pos.mpr htT)))))
  have hρc : ρ ≤ c / (2 * n) := min_le_left _ _
  have hρδ : ρ ≤ Real.sqrt δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρa : ρ ≤ Real.sqrt (t - a) / 2 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hρT : ρ ≤ Real.sqrt (T - t) / 2 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hsδ : ρ ^ 2 < δ := by
    have hh : ρ < Real.sqrt δ := hρδ.trans_lt (half_lt_self (Real.sqrt_pos.mpr hδ))
    have h := (sq_lt_sq₀ hρ.le (Real.sqrt_nonneg δ)).mpr hh
    simpa only [Real.sq_sqrt hδ.le] using h
  have hsa : ρ ^ 2 < t - a := by
    have hh := hρa.trans_lt (half_lt_self (Real.sqrt_pos.mpr (sub_pos.mpr hat)))
    have h := (sq_lt_sq₀ hρ.le (Real.sqrt_nonneg (t - a))).mpr hh
    simpa only [Real.sq_sqrt (sub_nonneg.mpr hat.le)] using h
  have hsT : ρ ^ 2 < T - t := by
    have hh := hρT.trans_lt (half_lt_self (Real.sqrt_pos.mpr (sub_pos.mpr htT)))
    have h := (sq_lt_sq₀ hρ.le (Real.sqrt_nonneg (T - t))).mpr hh
    simpa only [Real.sq_sqrt (sub_nonneg.mpr htT.le)] using h
  refine ⟨ρ, hρ, hsδ.le, by linarith only [hsa], by linarith only [hsT], ?_⟩
  have hnc : (n : ℝ) * ρ < c := by
    have h := (le_div_iff₀ (show (0 : ℝ) < 2 * n by positivity)).mp hρc
    nlinarith only [h, hcpos]
  exact (eventually_lt_of_lt_liminf hcf).mono fun k hk =>
    (ENNReal.ofReal_le_ofReal hnc.le).trans_lt hk

/-- **Child 2 of `R ⊆ R*`: chart realization of Definition 9.20 from a radius floor**
(`NoncollapsedChartRealizationStatement`; Bamler III l.5304, `Lem_tdrrm`, and l.5277). -/
theorem noncollapsedChartRealization : NoncollapsedChartRealizationStatement.{u} E := by
  intro S τ₀ Y₀ hnc L X hlt hconv hrad
  obtain ⟨hτ₀, hτD, hY⟩ := hnc
  have htL : ((X none).time : ℝ) ∈ L.times := (L.pairs none).subset (X none).time.2
  obtain ⟨-, s₁, hs₁, hs₁D⟩ := (Set.ext_iff.mp L.times_eq _).mp htL
  let s₃ : ℝ := (s₁ + (X none).time) / 2
  have hs₁₃ : s₁ < s₃ := by simp only [s₃]; linarith
  have hs₃t : s₃ < (X none).time := by simp only [s₃]; linarith
  have hs₃T : s₃ ≤ S.time := (hs₃t.trans hlt).le
  have hs₃L : s₃ ∈ (L.pairs none).times := by
    apply L.setting.fullyDefined none
    exact (Set.ext_iff.mp L.times_eq s₃).mpr ⟨hs₃T, s₁, hs₁₃, hs₁D⟩
  let Tm : ℝ≥0 := (S.time - s₃).toNNReal
  have hTm : S.time - (Tm : ℝ) = s₃ := by
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hs₃T)]
    ring
  have hseg : ∀ k, s₁ ∈ S.domain (L.subsequence k) →
      Icc s₁ S.time ⊆ S.domain (L.subsequence k) := fun k hk =>
    (S.ordConnected _).out hk (S.isGreatest _).1
  have hrows : ∀ᶠ k in atTop, S.time - (Tm : ℝ) ∈ S.domain (L.subsequence k) :=
    hs₁D.mono fun k hk => hTm ▸ hseg k hk ⟨hs₁₃.le, hs₃T⟩
  obtain ⟨A, hA⟩ := L.eventually_mem_rowFlow_parabolicNeighborhood X hconv Tm
    (hTm ▸ hs₃L) (hTm ▸ hs₃t) hrows
  let δ : ℝ≥0 := ⟨min τ₀ ((s₃ - s₁) / 2), le_min hτ₀.le (by linarith)⟩
  have hδ : (0 : ℝ) < δ := lt_min hτ₀ (by linarith)
  have hδτ : (δ : ℝ) ≤ τ₀ := min_le_left _ _
  have hδs : (δ : ℝ) ≤ (s₃ - s₁) / 2 := min_le_right _ _
  obtain ⟨ρ, hρ, hsmall, hlo, hhi, hcurv⟩ := exists_scale_of_liminf_pos' hrad
    (NeZero.pos (Module.finrank ℝ E)) hs₁ hlt hδ
  let B := waitingTransportNashBudget (Module.finrank ℝ E) Y₀ (A / NNReal.sqrt δ) (Tm / δ)
  refine ⟨ρ, noncollapseVolumeConstant (Module.finrank ℝ E) * Real.exp (-B) *
    (ρ / 2) ^ Module.finrank ℝ E, hρ, by
      have := noncollapseVolumeConstant_pos (Module.finrank ℝ E)
      positivity, ?_⟩
  have htime : Tendsto (fun k => ((X (some k)).time : ℝ)) atTop (𝓝 ((X none).time : ℝ)) :=
    hconv.1
  filter_upwards [hcurv, hA, hs₁D,
    htime.eventually (eventually_gt_nhds (by linarith only [hlo] :
      s₁ + ρ ^ 2 < ((X none).time : ℝ))),
    htime.eventually (eventually_lt_nhds (by linarith only [hhi] :
      ((X none).time : ℝ) < S.time - ρ ^ 2))]
    with k hck hAk hsk hk₁ hk₂
  obtain ⟨hb, hmem⟩ := hAk
  have hamem : min s₁ (S.time - τ₀) ∈ S.domain (L.subsequence k) := by
    rcases min_choice s₁ (S.time - τ₀) with h | h <;> rw [h]
    · exact hsk
    · exact hτD _
  have hslab : Icc (min s₁ (S.time - τ₀)) S.time ⊆ S.domain (L.subsequence k) :=
    fun r hr => (S.ordConnected _).out hamem (S.isGreatest _).1 hr
  have hwait : min s₁ (S.time - τ₀) ≤ S.time - Tm - 2 * (δ : ℝ) := by
    rw [hTm]
    linarith [min_le_left s₁ (S.time - τ₀)]
  have hN := pointedNashEntropy_ge_of_original_parabolicNeighborhood
    (S.solution (L.subsequence k)) (S.ordConnected _) subset_rfl (S.isRicciFlowOn _)
    (S.isKernel _) ⟨S.time, (S.isGreatest _).1⟩ (X (some k)).time A Tm δ
    (by exact_mod_cast hδ) hslab hwait hδτ (min_le_right _ _) hρ hsmall (S.pole _)
    (L.rowPoint k (X (some k))) hmem (hY _)
  exact S.exists_rowRegularChart (L.subsequence k) (X (some k)) ρ B s₁ S.time hρ
    (hs₁.trans hlt) (hseg k hsk) hck
    (fun r hr => ⟨by linarith only [hr.1, hk₁], by linarith only [hr.2, hk₂]⟩) hN

/-- **`R ⊆ R*` below the final time (`Cor_RRstar_RR`), closed over the radius transfer
alone.** -/
theorem noncollapsedRegularSubsetStar_of_radiusTransfer
    (htr : NoncollapsedRadiusTransferStatement.{u} E) :
    NoncollapsedRegularSubsetStarStatement.{u} E :=
  noncollapsedRegularSubsetStar_of_children htr noncollapsedChartRealization

/-- **Theorem 2.5 below the final time (`R* = R`), closed over the radius transfer alone.** -/
theorem noncollapsedRegularStar_of_radiusTransfer
    (htr : NoncollapsedRadiusTransferStatement.{u} E) :
    NoncollapsedRegularStarStatement.{u} E :=
  noncollapsedRegularStar_of_children htr noncollapsedChartRealization

end RicciFlow.Bamler.Structure
