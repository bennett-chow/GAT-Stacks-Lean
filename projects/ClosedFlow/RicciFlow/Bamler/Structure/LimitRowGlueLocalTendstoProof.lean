/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueLocalAtlasTendsto
import RicciFlow.Bamler.Structure.LimitRowLocalChartsRadiusCapture
import RicciFlow.Bamler.MetricFlow.ParabolicLimitIdentificationLocal
import RicciFlow.Bamler.MetricFlow.SuperRicciFlowCompactnessClass

/-! # Point convergence of one atlas member, over a window-to-slab transfer child

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31(c),
l.5430; journal Theorem 9.21(c)), proof l.6018–6186, in atlas form; journal Theorem 6.13.

`limitRowGlueLocalTendsto_of_transfer` proves the frozen `LimitRowGlueLocalTendstoStatement E`
(`LimitRowGlueLocalAtlasTendsto.lean`) over one child,
`LimitRowGlueLocalTendstoTransferStatement E` (**window to slab transfer**).

*Proved here.* Let `x = K.lim(p, t)`, `t = t(x)`.

* **Capture.** For every neighbourhood `U` of `p`, eventually `y k = ψ^K_k(K.lim(p', t))` for
  some `p' ∈ U`: a compact closed `g^∞_t`-ball `B̄(p, r) ⊆ U`
  (`exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds`), `g^∞_t ≤ 2 ψ_k^* g_k` on
  it for large `k` (`convergenceChart_eventually_metric_le_two_pull`), and the ball capture
  through the stage slice (`LimitRow.windowRegularChart_ball_capture`). The slice reads are
  eventually injective, so the chosen preimages `p''_k` tend to `p`.
* **Static charts.** The stage charts are static in the row manifold
  (`LimitRow.windowRegularChart_slice_eq_of_mem`), so the stage chart point
  `(K.chart k)(toCarrier_k p''_k, s k)` is `(y k, s k)` once `s k` lies in the limit chart
  times (a neighbourhood of `t`, `lrglLim_times_mem_nhds`).
* **Theorem 9.21(c).** `(p''_k, s k) → (p, t)`, so by `K.converges_iff` these chart points
  converge to `x` within the window correspondence along `τ`
  (`pointConvergesWithin_reindex_map_map` removes the reindex along `id`).
* **Slab points.** For every `k` the point `(y k, s k)` is a point of the slab pair, since the
  pole kernel of a row has full support before the pole (`sliceSupport_..._eq_univ`, the row
  being connected). The early terms are therefore defined, and agree eventually with the window
  points.

The child turns the window convergence into convergence within `C`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Metric
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The child -/

variable (E) in
/-- **Child (window to slab transfer of point convergence).** In a window setting of a
limit-row slab limit, let window points `X k` of the rows `φ (τ k + M)` converge, within the
window correspondence along `τ`, to the window point of `x` (`t(x) ∈ (a, 0)`), and let slab
points `xs k` of the same rows agree with `X k` (time and row point) for large `k`. Then the
`xs k` converge to `x` within `C` along `k ↦ τ k + M`.

*Why it is true.* Point convergence (journal Definition 6.10) asks for the convergence of the
backward kernels on every compact `[a₁, b₁] ⊆ (-∞, t(x))`. On the part inside the window this
is the window convergence (the window correspondence is a restriction of `C`; see
`lrpl_conjugateFlowConvergesWithinOnCompacts_of_restrictIndexed`). Below the window: pass to a
subsequence along which the slab pairs converge time-wise at almost every time
(`ConvergesWithinOnWindows.exists_timewise_window`) and whose window exceptional sets have
summable volumes; then almost every `T ∈ (a, t(x))` is eventually unexceptional, so the kernels
`ν_{xs k; T}` converge strictly at `T` (ambient `W₁`), and journal Theorem 6.13
(`ConvergesWithinOnCompacts.pointConvergesWithin`, with `J ∪ {T}`) gives convergence of the
kernel flows on the closed past of `T`. Joining the two pieces and arguing along every
subsequence (`pointConvergesWithin_of_forall_subseq`) gives the whole sequence. Early terms are
immaterial: the defining clauses are eventual. Size: about 400–600 lines (Borel–Cantelli
selection, Theorem 6.13 at `T`, gluing of the two windows, subsequence argument). -/
def LimitRowGlueLocalTendstoTransferStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ τ : ℕ → ℕ, StrictMono τ →
      ∀ (x : R.flow.SpaceTime) (hsw : (x.time : ℝ) ∈ Ioo a 0)
        (X : ∀ k, (limitRowWindow Z φ R M a (some (τ k))).flow.SpaceTime),
        ((limitRowWindowCorrespondence Z φ R C M a).reindex
          (Option.map τ)).PointConvergesWithin
          (fun o => (extend (P := fun o => limitRowWindow Z φ R M a (o.map τ))
            (limitRowWindowPoint Z φ R M a x.time.2 hsw x.point) X o).time)
          (fun o => (extend (P := fun o => limitRowWindow Z φ R M a (o.map τ))
            (limitRowWindowPoint Z φ R M a x.time.2 hsw x.point) X o).point)
          (∅ ∩ Ioo a 0) →
      ∀ xs : ∀ k, (Z (φ (τ k + M))).slabPair.flow.SpaceTime,
        (∀ᶠ k in atTop, ((xs k).time : ℝ) = (X k).time ∧
          (show (Z (φ (τ k + M))).M from (xs k).point.val) =
            (show (Z (φ (τ k + M))).M from (X k).point.val)) →
        (C.reindex (Option.map fun k => τ k + M)).PointConvergesWithin
          (fun o => (extend (P := fun o => limitRowFamily Z φ R (o.map fun k => τ k + M))
            x xs o).time)
          (fun o => (extend (P := fun o => limitRowFamily Z φ R (o.map fun k => τ k + M))
            x xs o).point) ∅

/-! ## Two facts -/

/-- Before the pole, the pole kernel of a row has full support. -/
private theorem lrglt_support_eq_univ [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (X : LimitRow.{u} E Y) {t : ℝ} (ht : t ∈ Ico X.shiftStart 0) :
    (X.slabConjugate.probability ⟨t, Ico_subset_Icc_self ht⟩ :
      Measure (X.slabFlow.Slice ⟨t, Ico_subset_Icc_self ht⟩)).support = univ := by
  rw [MetricFlow.ConjugateHeatFlow.support_eq_sliceSupport _ _ ⟨t, Ico_subset_Icc_self ht⟩
    ⟨0, X.isGreatest_slab.1⟩ ht.2]
  unfold LimitRow.slabFlow metricFlowOfRicciFlowOn
  exact sliceSupport_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ ordConnected_Icc _ _ _
    (t := ⟨0, X.isGreatest_slab.1⟩) ht.2

/-- The slab point of a row at a time before the pole. -/
private def lrgltSlabPoint [NeZero (Module.finrank ℝ E)] {Y : ℝ} (X : LimitRow.{u} E Y)
    {t : ℝ} (ht : t ∈ Ico X.shiftStart 0) (z : X.M) : X.slabPair.flow.SpaceTime :=
  ⟨⟨t, Ico_subset_Icc_self ht⟩, (⟨z, by rw [lrglt_support_eq_univ X ht]; exact mem_univ _⟩ :
    {w // w ∈ (X.slabConjugate.probability ⟨t, Ico_subset_Icc_self ht⟩ :
      Measure (X.slabFlow.Slice ⟨t, Ico_subset_Icc_self ht⟩)).support})⟩

/-! ## The proof -/

/-- **Point convergence of one atlas member over the window-to-slab transfer child** (see the
module docstring). -/
theorem limitRowGlueLocalTendsto_of_transfer
    (htr : LimitRowGlueLocalTendstoTransferStatement.{u} E) :
    LimitRowGlueLocalTendstoStatement.{u} E := by
  classical
  intro _ Y Z hlim φ R C hZ a M hlt hS τ hτ K x hx s hs hsI y hy
  obtain ⟨hsw, q, hq⟩ := id hx
  have htime : (q.2 : ℝ) = x.time := congrArg (fun z => (z.time : ℝ)) hq
  have hs' : Tendsto s atTop (𝓝 (q.2 : ℝ)) := by rw [htime]; exact hs
  -- capture into every neighbourhood of `p`
  have hcap : ∀ U ∈ 𝓝 q.1, ∀ᶠ k in atTop, ∃ p' ∈ U, ∃ ht : (q.2 : ℝ) ∈ (K.chart k).times,
      (show (Z (φ (τ k + M))).M from ((K.chart k).slice ⟨q.2, ht⟩ (K.toCarrier k p')).val) =
        y k := by
    intro U hU
    obtain ⟨r, hr, hBc, hBU⟩ :=
      exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds (K.lim.metric q.2) q.1 hU
    have hIcc : Icc (q.2 : ℝ) q.2 ⊆ K.lim.times := fun t ht => by
      rw [show t = q.2 from le_antisymm ht.2 ht.1]
      exact q.2.2
    have hε : 0 < r / Real.sqrt 2 := div_pos hr (Real.sqrt_pos.2 two_pos)
    filter_upwards [K.eventually_embedding,
      convergenceChart_eventually_metric_le_two_pull K hBc hIcc, hy _ hε] with k hemb hmt hyk
    obtain ⟨hloc, hpull⟩ := hmt
    have htk : (q.2 : ℝ) ∈ (K.chart k).times := hemb.1 q.2.2
    rw [lrglMap_eq K k hx q hq htk, ← htime] at hyk
    obtain ⟨p', hp', hp'y⟩ := LimitRow.windowRegularChart_ball_capture (Z (φ (τ k + M))) a
      (hlt (τ k)) (K.chart k) ⟨q.2, htk⟩ hloc hemb.2.1 (K.lim.metric q.2) two_pos hr hBc
      (fun z hz v => hpull q.2 ⟨le_rfl, le_rfl⟩ z hz v) (y k)
      (lt_of_eq_of_lt (DifferentialGeometry.riemannianEDistOf_comm _ _ _) hyk)
    exact ⟨p', hBU hp', htk, hp'y⟩
  -- the chosen preimages
  let pp : ℕ → K.lim.Carrier := fun k =>
    if h : ∃ p', ∃ ht : (q.2 : ℝ) ∈ (K.chart k).times,
        (show (Z (φ (τ k + M))).M from
          ((K.chart k).slice ⟨q.2, ht⟩ (K.toCarrier k p')).val) = y k
    then h.choose else q.1
  have hpp : ∀ᶠ k in atTop, ∃ ht : (q.2 : ℝ) ∈ (K.chart k).times,
      (show (Z (φ (τ k + M))).M from
        ((K.chart k).slice ⟨q.2, ht⟩ (K.toCarrier k (pp k))).val) = y k := by
    filter_upwards [hcap univ univ_mem] with k hk
    obtain ⟨p', -, ht, hp'⟩ := hk
    have h : ∃ p', ∃ ht : (q.2 : ℝ) ∈ (K.chart k).times,
        (show (Z (φ (τ k + M))).M from
          ((K.chart k).slice ⟨q.2, ht⟩ (K.toCarrier k p')).val) = y k := ⟨p', ht, hp'⟩
    have he : pp k = h.choose := dite_eq_left h
    rw [he]
    exact h.choose_spec
  have hppt : Tendsto pp atTop (𝓝 q.1) := by
    refine fun U hU => mem_map.2 ?_
    filter_upwards [hcap U hU, hpp, K.eventually_embedding] with k hk hk' hemb
    obtain ⟨p', hp'U, ht, hp'⟩ := hk
    obtain ⟨ht', hpk⟩ := hk'
    have he : pp k = p' := hemb.2.1 ((K.chart k).injective_slice _
      (Subtype.ext (hpk.trans hp'.symm)))
    change pp k ∈ U
    rw [he]
    exact hp'U
  -- the window points
  have ha0 : a < 0 := hsw.1.trans hsw.2
  have hfb : ∀ k, a / 2 ∈ (limitRowWindow Z φ R M a (some (τ k))).times := fun k => by
    have h1 := hlt (τ k)
    change a / 2 ∈ (Icc (Z (φ (τ k + M))).shiftStart 0 ∩ Ioo a 0) ∩
      Icc (Z (φ (τ k + M))).shiftStart 0
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by linarith, by linarith⟩
  let Xw : ∀ k, (limitRowWindow Z φ R M a (some (τ k))).flow.SpaceTime := fun k =>
    if h : s k ∈ (K.chart k).times then (K.chart k).toSpaceTime (K.toCarrier k (pp k), ⟨s k, h⟩)
    else ⟨⟨a / 2, hfb k⟩, Classical.choice (MetricFlowPair.nonempty_slice _ ⟨a / 2, hfb k⟩)⟩
  have hXw : ∀ k (h : s k ∈ (K.chart k).times),
      Xw k = (K.chart k).toSpaceTime (K.toCarrier k (pp k), ⟨s k, h⟩) := fun k h =>
    dite_eq_left h
  have hlimt : K.lim.times ∈ 𝓝 (q.2 : ℝ) := lrglLim_times_mem_nhds hlim hZ K q.1 q.2.2
  obtain ⟨l, u', ⟨hl, hu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1 hlimt
  -- Theorem 9.21(c) in the window
  have hconv := (K.converges_iff id strictMono_id q.1 q.2 Xw).2
    ⟨fun k => (pp k, s k), by
      filter_upwards [K.eventually_embedding, hs'.eventually hlimt] with k hemb hlk
      exact ⟨hemb.1 hlk, hlk, (hXw k (hemb.1 hlk)).symm⟩,
      hppt.prodMk_nhds hs'⟩
  have hw := pointConvergesWithin_reindex_map_map (P := limitRowWindow Z φ R M a)
    (C := limitRowWindowCorrespondence Z φ R C M a) (σ := τ) (κ := id)
    (K.lim.toSpaceTime q) Xw hconv
  rw [hq] at hw
  -- the slab points
  let xs : ∀ k, (Z (φ (τ k + M))).slabPair.flow.SpaceTime := fun k =>
    lrgltSlabPoint (Z (φ (τ k + M))) (hsI k) (y k)
  refine ⟨xs, fun k => ⟨rfl, rfl⟩, htr Y Z hlim φ R C hZ a M hlt hS τ hτ x hsw Xw hw xs ?_⟩
  filter_upwards [hpp, K.eventually_embedding, hs'.eventually hlimt,
    hs'.eventually (Ioo_mem_nhds hl hu)] with k hk hemb hlk hIoo
  obtain ⟨ht, hpk⟩ := hk
  have h : s k ∈ (K.chart k).times := hemb.1 hlk
  have hO : Ioo l u' ⊆ (K.chart k).times := hlu.trans hemb.1
  suffices key : ∀ w : (limitRowWindow Z φ R M a (some (τ k))).flow.SpaceTime,
      w = (K.chart k).toSpaceTime (K.toCarrier k (pp k), ⟨s k, h⟩) →
      ((xs k).time : ℝ) = w.time ∧ (show (Z (φ (τ k + M))).M from (xs k).point.val) =
        (show (Z (φ (τ k + M))).M from w.point.val) from key _ (hXw k h)
  rintro w rfl
  refine ⟨rfl, ?_⟩
  have hst := LimitRow.windowRegularChart_slice_eq_of_mem (Z (φ (τ k + M))) a (hlt (τ k))
    (K.chart k) (hS.hConcentrated (some (τ k))) isOpen_Ioo ordConnected_Ioo hO
    (K.toCarrier k (pp k)) hIoo ⟨hl, hu⟩
  exact (hst.trans hpk).symm

end RicciFlow.Bamler.Structure
