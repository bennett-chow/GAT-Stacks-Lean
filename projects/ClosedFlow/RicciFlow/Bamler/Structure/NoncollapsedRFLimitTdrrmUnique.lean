/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitTdrrm
import RicciFlow.Bamler.Structure.OriginalCurvatureRadiusSequence
import RicciFlow.Bamler.MetricFlow.Lemma923ChartExport
import RicciFlow.Bamler.MetricFlow.ConvergenceChartKernelPairAll
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealization
import RicciFlow.Bamler.MetricFlow.ConjugateSupportFlowIsometry
import RicciFlow.Bamler.MetricFlow.FlowIsometryRegularChart

/-! # The uniqueness child of `Lem_tdrrm`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_RRstar_conv` (b), l.4778–4791.
`NoncollapsedRFLimitTdrrmUniqueStatement` is proved.

* **Worldlines of row charts** (`row_chart_worldline`): a regular chart of a row pair keeps its
  point of `M_i` on every closed window of its open times. The slice transitions of the
  `H_n`-concentrated row flow are time independent, and the identity chart of the row has fixed
  worldlines.
* **Spatial proximity** (`tendsto_edist_of_worldline`): two families converging within `𝔉` to a
  point of a convergence chart (Bamler II, Theorem 9.21 (c), the maps `ψ_i`) have row distance
  tending to `0`, since `ψ_i` is eventually `2`-Lipschitz near the point (Theorem 9.21 (a)).
* At `x ∈ ℛ*(κ)` the uniform chart clause of Lemma 9.23 (`lemma923_chart_uniform_bounded`)
  supplies such charts along a further subsequence of every subsequence, so the row distance
  tends to `0` along `κ`; the curvature radius is `1`-Lipschitz in space with
  `|∂_t r_Rm²| ≤ C(n)` (`curvatureRadius_liminf_limsup_eq_of_tendsto`), so both families have the
  same `liminf` and `limsup` of radii.

Box #6, `bamStruct_thm_2_5*`, `Cor_RRstar_RR`, `Box210NullEveryStatement` and `ℛ = ℛ*` are not
used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Topology ENNReal NNReal Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-! ## Spatial proximity in a convergence chart -/

section Proximity

universe u v w

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- Near an interior chart point, stage slices of nearby chart points are eventually close. -/
private theorem chart_spatial_proximity' (K : ConvergenceChart P C J) {t₀ : ℝ}
    (ht₀ : t₀ ∈ interior K.lim.times)
    (p : K.lim.Carrier) {q : ℕ → K.lim.Carrier} {t : ℕ → ℝ}
    (hq : Tendsto q atTop (𝓝 p)) (ht : Tendsto t atTop (𝓝 t₀)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ hk : t k ∈ (K.chart k).times,
      edist ((K.chart k).slice ⟨t k, hk⟩ (K.toCarrier k p))
        ((K.chart k).slice ⟨t k, hk⟩ (K.toCarrier k (q k))) < ENNReal.ofReal ε := by
  obtain ⟨R, hR, _, δ, hδ, _, hb⟩ := K.exists_local_eventually_edist_le ht₀ p
  have htime : ∀ᶠ k in atTop, t k ∈ Icc (t₀ - δ) (t₀ + δ) :=
    ht.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have hqR := hq.eventually (RicciFlow.Geometry.eventually_riemannianEDistOf_lt (K.lim.metric t₀) p
    (ENNReal.ofReal_pos.mpr hR))
  have hqε := hq.eventually (RicciFlow.Geometry.eventually_riemannianEDistOf_lt (K.lim.metric t₀) p
    (ENNReal.ofReal_pos.mpr (half_pos hε)))
  filter_upwards [hb, htime, hqR, hqε] with k hbk htk hRk hεk hk
  obtain ⟨hw, hh⟩ := hbk
  calc
    _ ≤ ENNReal.ofReal 2 * riemannianEDistOf (K.lim.metric t₀) p (q k) :=
      hh ⟨t k, htk⟩ (q k) hRk
    _ < ENNReal.ofReal 2 * ENNReal.ofReal (ε / 2) := by
      simpa only [mul_comm] using ENNReal.mul_lt_mul_left
        (by norm_num : ENNReal.ofReal (2 : ℝ) ≠ 0) ENNReal.ofReal_ne_top hεk
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring

/-- **Spatial proximity in a convergence chart, for flows with fixed worldlines.** Let the
stage flows carry projections `pt k` to spaces with symmetric distances `d k t` satisfying the
triangle inequality, computing the slice distances of every regular chart, and let every regular
chart keep its projection on each closed window of its open times. If two families converge
within `C` to a point `lim(p, t₀)` with `t₀` interior, their projections become close. -/
theorem tendsto_edist_of_worldline {M : ℕ → Type w}
    (pt : ∀ k, (P (some k)).flow.SpaceTime → M k) (d : ∀ k, ℝ → M k → M k → ℝ≥0∞)
    (hcomm : ∀ k t x y, d k t x y = d k t y x)
    (htri : ∀ k t x y z, d k t x z ≤ d k t x y + d k t y z)
    (hd : ∀ k (φ : (P (some k)).flow.RegularChart) (t : ℝ) (ht : t ∈ φ.times) (y z : φ.Carrier),
      edist (φ.slice ⟨t, ht⟩ y) (φ.slice ⟨t, ht⟩ z) =
        d k t (pt k (φ.toSpaceTime (y, ⟨t, ht⟩))) (pt k (φ.toSpaceTime (z, ⟨t, ht⟩))))
    (hwl : ∀ k (φ : (P (some k)).flow.RegularChart) {a b : ℝ} (hab : Icc a b ⊆ φ.openTimes)
      (y : φ.Carrier) (s t : Icc a b),
      pt k (φ.toSpaceTime (y, ⟨s, (hab s.2).1⟩)) = pt k (φ.toSpaceTime (y, ⟨t, (hab t.2).1⟩)))
    (Q : ConvergenceChart P C J) (p : Q.lim.Carrier) {t₀ : ℝ} (ht₀ : t₀ ∈ interior Q.lim.times)
    (xs ys : ∀ k, (P (some k)).flow.SpaceTime)
    (hx : C.PointConvergesWithin
      (fun o => (extend (Q.lim.toSpaceTime (p, ⟨t₀, interior_subset ht₀⟩)) xs o).time)
      (fun o => (extend (Q.lim.toSpaceTime (p, ⟨t₀, interior_subset ht₀⟩)) xs o).point) J)
    (hy : C.PointConvergesWithin
      (fun o => (extend (Q.lim.toSpaceTime (p, ⟨t₀, interior_subset ht₀⟩)) ys o).time)
      (fun o => (extend (Q.lim.toSpaceTime (p, ⟨t₀, interior_subset ht₀⟩)) ys o).point) J) :
    Tendsto (fun k => d k (xs k).time (pt k (xs k)) (pt k (ys k))) atTop (𝓝 0) := by
  obtain ⟨qx, hex, hqx⟩ := (Q.convergesIff_self p ⟨t₀, interior_subset ht₀⟩ xs).mp hx
  obtain ⟨qy, hey, hqy⟩ := (Q.convergesIff_self p ⟨t₀, interior_subset ht₀⟩ ys).mp hy
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds ht₀)
  let a := t₀ - δ / 2
  let b := t₀ + δ / 2
  have hwindow : Icc a b ⊆ interior Q.lim.times := by
    intro z hz
    apply hδsub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp only [a, b] at hz
    constructor <;> linarith [hz.1, hz.2]
  have hstage : ∀ᶠ k in atTop, Icc a b ⊆ (Q.chart k).openTimes := by
    filter_upwards [Q.eventually_embedding] with k hk z hz
    have hzlim := hwindow hz
    exact ⟨hk.1 (interior_subset hzlim), mem_nhdsWithin_of_mem_nhds
      (mem_of_superset (mem_interior_iff_mem_nhds.mp hzlim) hk.1)⟩
  have hhood : Icc a b ∈ 𝓝 t₀ :=
    Icc_mem_nhds (by dsimp [a]; linarith) (by dsimp [b]; linarith)
  have hxtime : ∀ᶠ k in atTop, (qx k).2 ∈ Icc a b :=
    ((continuous_snd.tendsto (p, t₀)).comp hqx).eventually hhood
  have hytime : ∀ᶠ k in atTop, (qy k).2 ∈ Icc a b :=
    ((continuous_snd.tendsto (p, t₀)).comp hqy).eventually hhood
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨e, -, he, heε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hepos : 0 < e := ENNReal.ofReal_pos.mp he
  have hpx := chart_spatial_proximity' Q ht₀ p ((continuous_fst.tendsto (p, t₀)).comp hqx)
    ((continuous_snd.tendsto (p, t₀)).comp hqx) (half_pos hepos)
  have hpy := chart_spatial_proximity' Q ht₀ p ((continuous_fst.tendsto (p, t₀)).comp hqy)
    ((continuous_snd.tendsto (p, t₀)).comp hqx) (half_pos hepos)
  filter_upwards [hex, hey, hstage, hxtime, hytime, hpx, hpy] with k hxk hyk hsk hxw hyw hpxk hpyk
  obtain ⟨hkx, -, hxeq⟩ := hxk
  obtain ⟨hky, -, hyeq⟩ := hyk
  have hw := hwl k (Q.chart k) hsk (Q.toCarrier k (qy k).1) ⟨(qx k).2, hxw⟩ ⟨(qy k).2, hyw⟩
  have hdx := hpxk hkx
  rw [hd] at hdx
  have hdy := hpyk hkx
  rw [hd] at hdy
  have hsum : ENNReal.ofReal (e / 2) + ENNReal.ofReal (e / 2) = ENNReal.ofReal e := by
    rw [← ENNReal.ofReal_add (half_pos hepos).le (half_pos hepos).le]
    congr 1
    ring
  rw [← hxeq, ← hyeq, ← hw]
  refine (le_of_lt ?_).trans heε.le
  rw [← hsum]
  refine (htri k _ _ _ _).trans_lt (ENNReal.add_lt_add ?_ hdy)
  rw [hcomm]
  exact hdx

end Proximity

/-! ## Worldlines of the row charts -/

namespace NoncollapsedRFLimit

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)

/-- **The identity chart of a row pair**: the identity chart of the row's Ricci flow, carried
to the support pair (of full support). -/
def rowIdChart (i : ℕ) : (L.pairs (some i)).flow.RegularChart :=
  (regularChartOfRicciFlowOn (limitTimes_ordConnected _) (limitTimes_leftOpen _)
      (L.toSmoothSeq.isRicciFlowOn i) (L.toSmoothSeq.isKernel i)).mapFlowIsometry
    (ofConjugateHeatFlowSupportFlowIsometry (L.toSmoothSeq.μ i) subset_rfl
      fun t => L.row_support_eq_univ i ⟨t, t.2⟩).symm

/-- **Row-chart worldlines**: a regular chart of a row pair keeps its point of `M_i` on each
closed window of its open times. The slice transitions of the `H_n`-concentrated row flow are
time independent, and the identity chart has fixed worldlines. -/
theorem row_chart_worldline (i : ℕ) (φ : (L.pairs (some i)).flow.RegularChart) {a b : ℝ}
    (hab : Icc a b ⊆ φ.openTimes) (p : φ.Carrier) (s t : Icc a b) :
    L.rowPoint i (φ.toSpaceTime (p, ⟨s, (hab s.2).1⟩)) =
      L.rowPoint i (φ.toSpaceTime (p, ⟨t, (hab t.2).1⟩)) := by
  let ψ := L.rowIdChart i
  have hF := MetricFlow.transitionsTimeIndependent_of_isHConcentrated
    RicciFlow.Analysis.Heat.localInitialRegularity (L.pairs_isHConcentrated (some i))
  let f : Icc a b → L.toSmoothSeq.M i := fun q =>
    L.rowPoint i (φ.toSpaceTime (p, ⟨q, (hab q.2).1⟩))
  have hloc : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq f).mpr
    intro q
    have hqJ : (q : ℝ) ∈ (L.pairs (some i)).times := φ.times_subset (hab q.2).1
    have hqψ : (q : ℝ) ∈ ψ.openTimes := ⟨hqJ, self_mem_nhdsWithin⟩
    obtain ⟨χ, U, hU, V, hV, hmap⟩ := hF φ ψ p (f q) q (hab q.2) hqψ rfl
    have hqV : (q : ℝ) ∈ V := mem_of_mem_nhdsWithin hqJ hV
    have hpU : p ∈ U := mem_of_mem_nhds hU
    have heq : f q = χ p := congrArg (L.rowPoint i) (hmap p hpU q (hab q.2).1 hqψ.1 hqV)
    have hc : Tendsto (fun r : Icc a b => (r : ℝ)) (𝓝 q) (𝓝[(L.pairs (some i)).times] (q : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.tendsto q,
        Eventually.of_forall fun r => φ.times_subset (hab r.2).1⟩
    filter_upwards [hc hV] with r hr
    exact (congrArg (L.rowPoint i)
      (hmap p hpU r (hab r.2).1 (φ.times_subset (hab r.2).1) hr)).trans heq.symm
  let : PreconnectedSpace (Icc a b) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  exact hloc.apply_eq_of_preconnectedSpace s t

/-- The rows are Ricci flow solutions in the sense of `IsSolutionOn`. -/
theorem rowSolution_isSolutionOn (i : ℕ) : IsSolutionOn (L.rowSolution i) := by
  obtain ⟨t, ht⟩ := (limitTimes_nontrivial (L.toSmoothSeq.T_pos i)).nonempty
  obtain ⟨s, hs, hst⟩ := limitTimes_leftOpen _ t ht
  exact (L.toSmoothSeq.isRicciFlowOn i).isSolutionOn_of_ordConnected
    (limitTimes_ordConnected _) hst ((limitTimes_ordConnected _).out hs ht)

end NoncollapsedRFLimit

/-! ## The uniqueness child -/

/-- **`NoncollapsedRFLimitTdrrmUniqueStatement`** (`Cl_rrm_RRstar_conv` (b), l.4778–4791). -/
theorem noncollapsedRFLimitTdrrmUnique : NoncollapsedRFLimitTdrrmUniqueStatement := by
  intro n _ Y₀ τ₀ Tinf L hS hIn κ hκ x hx ys ys' val hy hy' hv
  have hS' := hS.comp_strictMono hκ
  have htL : (x.time : ℝ) ∈ limitTimes Tinf := L.limit.subset x.time.2
  obtain ⟨W, hW, hcharts⟩ := uniformChartAt_of_export
    (P := fun o => pairFamily L.toSmoothSeq Tinf L.limit (o.map κ))
    (C := L.C.reindex (Option.map κ)) (J := ∅) _ _ _
    (lemma923_chart_uniform_bounded hS' _ _ _) x hx (limitTimes_exists_gt htL)
  have hprox : Tendsto (fun k => riemannianEDistOf (L.g (κ k) (ys k).time)
      (L.rowPoint (κ k) (ys k)) (L.rowPoint (κ k) (ys' k))) atTop (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    apply eventually_of_forall_subseq
    intro σ hσ
    obtain ⟨ns, hns, Q, hcover, hbelow⟩ := hcharts σ hσ
    have hm : StrictMono (σ ∘ ns) := hσ.comp hns
    obtain ⟨⟨p, t⟩, hpt⟩ := hcover (mem_of_mem_nhds hW)
    obtain ⟨s, hs, hts⟩ := hbelow (Q.lim.toSpaceTime (p, t)) ⟨(p, t), rfl⟩
    have hti := Q.mem_interior_times (hS'.comp_strictMono hm) p t.2 (L.fullyDefined hs) hts
    have hyκ := (pointConvergesWithin_congr (C := (L.C.reindex (Option.map κ)).reindex
      (Option.map (σ ∘ ns))) (extend_comp (P := fun o => pairFamily L.toSmoothSeq Tinf L.limit
        (o.map κ)) (σ ∘ ns) x ys) ∅).mp (hy.comp_strictMono hm)
    have hyκ' := (pointConvergesWithin_congr (C := (L.C.reindex (Option.map κ)).reindex
      (Option.map (σ ∘ ns))) (extend_comp (P := fun o => pairFamily L.toSmoothSeq Tinf L.limit
        (o.map κ)) (σ ∘ ns) x ys') ∅).mp (hy'.comp_strictMono hm)
    rw [← hpt] at hyκ hyκ'
    have hd := tendsto_edist_of_worldline
      (M := fun k => L.toSmoothSeq.M (κ ((σ ∘ ns) k)))
      (fun k z => L.rowPoint (κ ((σ ∘ ns) k)) z)
      (fun k t => riemannianEDistOf (L.g (κ ((σ ∘ ns) k)) t))
      (fun k t => riemannianEDistOf_comm (L.g (κ ((σ ∘ ns) k)) t))
      (fun k t => riemannianEDistOf_triangle (L.g (κ ((σ ∘ ns) k)) t))
      (fun k φ t ht y z => rfl)
      (fun k φ _ _ hab y s t => L.row_chart_worldline (κ ((σ ∘ ns) k)) φ hab y s t)
      Q p hti (fun k => ys ((σ ∘ ns) k)) (fun k => ys' ((σ ∘ ns) k)) hyκ hyκ'
    exact ⟨ns, hns, ENNReal.tendsto_nhds_zero.mp hd ε hε⟩
  have hgap : Tendsto (fun k => |((ys' k).time : ℝ) - (ys k).time|) atTop (𝓝 0) := by
    simpa only [SmoothConvergence.extend, sub_self, abs_zero] using (hy'.1.sub hy.1).abs
  obtain ⟨hli, hls⟩ := curvatureRadius_liminf_limsup_eq_of_tendsto
    (fun k => L.rowSolution (κ k)) (fun k => L.rowSolution_isSolutionOn (κ k))
    (fun k => limitTimes_ordConnected _) (fun k => interior_subset)
    (fun k => L.rowPoint (κ k) (ys k)) (fun k => L.rowPoint (κ k) (ys' k))
    (fun k => (ys' k).time) (fun k => (ys k).time)
    (Eventually.of_forall fun k => ⟨(L.pairs (some (κ k))).subset (ys' k).time.2,
      (L.pairs (some (κ k))).subset (ys k).time.2⟩) hgap hprox
  have h1 : liminf (fun k => L.rowRadius (κ k) (ys' k)) atTop = val :=
    hli.symm.trans hv.liminf_eq
  have h2 : limsup (fun k => L.rowRadius (κ k) (ys' k)) atTop = val :=
    hls.symm.trans hv.limsup_eq
  exact tendsto_of_liminf_eq_limsup h1 h2

end RicciFlow.Bamler.Structure
