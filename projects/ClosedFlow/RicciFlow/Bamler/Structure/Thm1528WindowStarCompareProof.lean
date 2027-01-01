/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1528WindowSelectionProof
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitTdrrmUnique
import RicciFlow.Bamler.Structure.LimitRowGlueJointRow
import RicciFlow.Bamler.Structure.BadRowSlabSettingTransfer
import RicciFlow.Bamler.MetricFlow.PointConvergenceCongr

/-! # `Cl_rrm_RRstar_conv` (b) across windows

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_RRstar_conv` (a),(b)
(l.4777–4791), in the window form of `Thm1528WindowSelectionProof.lean`.

* `restrictCorrespondence_pointConvergesWithin_shrink`, `selbr_window_shrink`: convergence
  within a window `(a, 0)` passes to every shorter window `(b, 0)`, `a ≤ b < t(z)`.
* `LimitRow.windowRegularChart_worldline`: regular charts of a window row keep their point of
  the row manifold over closed windows of their open times.
* `selbr_window_compare_of_smooth_gen`: on one window at a point of `ℛ*`, the curvature radii
  of any solutions `S k` carrying the translated row metrics (at offset `τ k`) agree in the
  limit along two converging families (Lemma 9.23 charts, `tendsto_edist_of_worldline`,
  `curvatureRadius_liminf_limsup_eq_of_tendsto`).
* `selbrCompare_of_children`: `SelbrCompare` for a radius `ρr` from `SelbrStarOfNeZero`
  (a nonzero limit puts the limit in `ℛ*`) and `SelbrSameWindowCompare`, by reading two
  families on a common tail and the common window `(max a a', 0)`.
* Both children are proved for the original row radius and for the slab radius.

## Headlines

`thm1528WindowStarCompare`, `thm1528WindowCompare`, `thm1528WindowPointSelection`,
`thm1560WindowCompare`, `thm1560WindowPointSelection`.

The hypothesis `X none ∈ ℛ*` of `Thm1528WindowStarCompareStatement` is not used: a nonzero
radius limit along either family puts the limit in `ℛ*` on the common window
(`limitRowWindowChartRealization`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open scoped ENNReal NNReal Topology Manifold
universe u v uE
namespace RicciFlow.Bamler.Structure

/-! ## Shrinking the window of a converging family -/

/-- **Measure convergence passes to a smaller window.** If `W' ⊆ W` contains all terminal
times, measure convergence in the pairs and correspondence restricted to `W` gives it in those
restricted to `W'`, with the retained set intersected with `W'`: every compact interval tested
on `W'` is tested on `W`, with the same exceptional sets, embeddings and kernels. -/
theorem restrictCorrespondence_measureConvergesWithin_shrink
    {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
    {W W' : Set ℝ} (hW : W' ⊆ W)
    (t : ∀ o, ((P o).restrict (inter_subset_left : I o ∩ W ⊆ I o)).times)
    (ht : ∀ o, (t o : ℝ) ∈ W')
    (μ : ∀ o, ProbabilityMeasure
      (((P o).restrict (inter_subset_left : I o ∩ W ⊆ I o)).flow.Slice (t o)))
    (J : Set ℝ) :
    let t' : ∀ o, ((P o).restrict (inter_subset_left : I o ∩ W' ⊆ I o)).times :=
      fun o => ⟨t o, ⟨⟨(t o).2.1.1, ht o⟩, (t o).2.2⟩⟩
    (restrictIndexedCorrespondence P C W).MeasureConvergesWithin t μ (J ∩ W) →
      (restrictIndexedCorrespondence P C W').MeasureConvergesWithin t' μ (J ∩ W') := by
  dsimp only
  unfold MetricFlow.Correspondence.MeasureConvergesWithin
  rintro ⟨hlim, h⟩
  refine ⟨hlim, ?_⟩
  intro a b hab'
  have hW' : Icc a b ⊆ W' := fun s hs => (hab' hs).1.1.2
  have hab : Icc a b ⊆ ((I none ∩ W) ∩ (P none).times) ∩ Iio (t none : ℝ) := fun s hs =>
    ⟨⟨⟨(hab' hs).1.1.1, hW (hW' hs)⟩, (hab' hs).1.2⟩, (hab' hs).2⟩
  obtain ⟨hJ, hnJ, E, hE, hgood, hvol, hw⟩ := h a b hab
  have hset (o : Option ℕ) (n : ℕ) :
      ((((P o).restrict (inter_subset_left : I o ∩ W' ⊆ I o)).times ∩ Iio (t o : ℝ)) ∩
          ((A ∩ W') ∩ Icc a b)) \ E n =
        ((((P o).restrict (inter_subset_left : I o ∩ W ⊆ I o)).times ∩ Iio (t o : ℝ)) ∩
          ((A ∩ W) ∩ Icc a b)) \ E n := by
    ext s
    constructor
    · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨h5, h6⟩, h7⟩, h8⟩
      exact ⟨⟨⟨⟨⟨h1, hW h2⟩, h3⟩, h4⟩, ⟨h5, hW h6⟩, h7⟩, h8⟩
    · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨h5, h6⟩, h7⟩, h8⟩
      exact ⟨⟨⟨⟨⟨h1, hW' h7⟩, h3⟩, h4⟩, ⟨h5, hW' h7⟩, h7⟩, h8⟩
  refine ⟨?_, ?_, E, ?_, ?_, hvol, ?_⟩
  · exact fun s hs => hab' hs.2
  · filter_upwards [hnJ] with n hn
    intro s hs
    have h := hn ⟨⟨hs.1.1, hW hs.1.2⟩, hs.2⟩
    exact ⟨⟨⟨h.1.1.1, hs.1.2⟩, h.1.2⟩, h.2⟩
  · intro n
    refine ⟨(hE n).1, fun s hs => ?_⟩
    have h := (hE n).2 hs
    exact ⟨⟨h.1.1, hW' h.2⟩, h.2⟩
  · filter_upwards [hgood] with n hn
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      have h := hn.1 ⟨⟨⟨hs.1.1.1, hW hs.1.1.2⟩, hs.1.2⟩,
        ⟨⟨⟨hs.2.1.1.1, hW hs.2.1.1.2⟩, hs.2.1.2⟩, hs.2.2⟩⟩
      rw [hset (some n)]
      exact h
    · rw [hset (some n), hset none]
      exact hn.2.1
    · intro s hs
      have hs' := hs
      rw [hset none] at hs'
      have hc := hn.2.2 hs'
      have hsW : s ∈ W' := hW' hs.1.2.2
      exact ⟨⟨⟨⟨hc.1.1.1.1, ⟨⟨hc.1.1.1.2.1.1, hsW⟩, hc.1.1.1.2.2⟩⟩, ⟨hc.1.1.2.1, hsW⟩⟩,
          ⟨⟨hc.1.2.1.1, hsW⟩, hc.1.2.2⟩⟩,
        ⟨⟨⟨hc.2.1.1.1, ⟨⟨hc.2.1.1.2.1.1, hsW⟩, hc.2.1.1.2.2⟩⟩, ⟨hc.2.1.2.1, hsW⟩⟩,
          ⟨⟨hc.2.2.1.1, hsW⟩, hc.2.2.2⟩⟩⟩
  · intro ε hε
    filter_upwards [hw ε hε] with n hn
    intro s hsn hs0 hc hsE
    have hsn' : s ∈ ((I (some n) ∩ W) ∩ (P (some n)).times) ∩ Iio (t (some n) : ℝ) :=
      ⟨⟨⟨hsn.1.1.1, hW hsn.1.1.2⟩, hsn.1.2⟩, hsn.2⟩
    have hs0' : s ∈ ((I none ∩ W) ∩ (P none).times) ∩ Iio (t none : ℝ) :=
      ⟨⟨⟨hs0.1.1.1, hW hs0.1.1.2⟩, hs0.1.2⟩, hs0.2⟩
    exact hn s hsn' hs0'
      ⟨⟨⟨⟨hc.1.1.1.1, ⟨⟨hc.1.1.1.2.1.1, hW hc.1.1.1.2.1.2⟩, hc.1.1.1.2.2⟩⟩,
          ⟨hc.1.1.2.1, hW hc.1.1.2.2⟩⟩, ⟨⟨hc.1.2.1.1, hW hc.1.2.1.2⟩, hc.1.2.2⟩⟩,
        ⟨⟨⟨hc.2.1.1.1, ⟨⟨hc.2.1.1.2.1.1, hW hc.2.1.1.2.1.2⟩, hc.2.1.1.2.2⟩⟩,
          ⟨hc.2.1.2.1, hW hc.2.1.2.2⟩⟩, ⟨⟨hc.2.2.1.1, hW hc.2.2.1.2⟩, hc.2.2.2⟩⟩⟩ hsE

/-- **Point convergence passes to a smaller window**: the measure form
`restrictCorrespondence_measureConvergesWithin_shrink` for point masses. -/
theorem restrictCorrespondence_pointConvergesWithin_shrink
    {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
    {W W' : Set ℝ} (hW : W' ⊆ W)
    (t : ∀ o, ((P o).restrict (inter_subset_left : I o ∩ W ⊆ I o)).times)
    (ht : ∀ o, (t o : ℝ) ∈ W')
    (x : ∀ o, ((P o).restrict (inter_subset_left : I o ∩ W ⊆ I o)).flow.Slice (t o))
    (J : Set ℝ) :
    let t' : ∀ o, ((P o).restrict (inter_subset_left : I o ∩ W' ⊆ I o)).times :=
      fun o => ⟨t o, ⟨⟨(t o).2.1.1, ht o⟩, (t o).2.2⟩⟩
    (restrictIndexedCorrespondence P C W).PointConvergesWithin t x (J ∩ W) →
      (restrictIndexedCorrespondence P C W').PointConvergesWithin t' x (J ∩ W') :=
  restrictCorrespondence_measureConvergesWithin_shrink P C hW t ht
    (fun o => (Measure.dirac (x o)).toProbabilityMeasure) J

/-! ## Worldlines of window-row charts -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- An untranslated row time of a slab time lies in the row's time domain. -/
theorem LimitRow.T_add_mem_D {Y : ℝ} (X : LimitRow.{u} E Y) {s : ℝ}
    (hs : s ∈ Icc X.shiftStart 0) : X.T + s ∈ X.D.carrier := by
  have h := X.shift_slab_subset hs
  rw [Set.mem_preimage, div_one] at h
  exact h

/-- **Window-row charts have fixed worldlines in the row manifold.** For a limit row whose slab
starts below `a`, a regular chart of the `H`-concentrated window flow keeps its point of the
row manifold over every closed window of its open times (the local statement
`LimitRow.eventually_windowRegularChart_slice_eq` on the connected window). -/
theorem LimitRow.windowRegularChart_worldline [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (X : LimitRow.{u} E Y) (a : ℝ) (hlt : X.shiftStart < a)
    (c : (X.slabPair.restrict
      (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.RegularChart)
    {H : ℝ≥0} (hH : (X.slabPair.restrict
      (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.IsHConcentrated H)
    {s₀ s₁ : ℝ} (hab : Icc s₀ s₁ ⊆ c.openTimes) (y : c.Carrier) (s t : Icc s₀ s₁) :
    (show X.M from (c.toSpaceTime (y, ⟨s, (hab s.2).1⟩)).point.val) =
      (show X.M from (c.toSpaceTime (y, ⟨t, (hab t.2).1⟩)).point.val) := by
  let f : Icc s₀ s₁ → X.M := fun q => (show X.M from (c.slice ⟨q, (hab q.2).1⟩ y).val)
  have hloc : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq f).mpr
    intro q
    have hq := hab q.2
    have hqI : (q : ℝ) ∈ (Icc X.shiftStart 0 ∩ Ioo a 0) ∩ X.slabPair.times :=
      c.times_subset hq.1
    have hIo : Ioo a 0 ⊆ (Icc X.shiftStart 0 ∩ Ioo a 0) ∩ X.slabPair.times := fun r hr =>
      ⟨⟨⟨(hlt.trans hr.1).le, hr.2.le⟩, hr⟩,
        X.slabPair_isFullyDefinedOn ⟨(hlt.trans hr.1).le, hr.2.le⟩⟩
    have hnI : (Icc X.shiftStart 0 ∩ Ioo a 0) ∩ X.slabPair.times ∈ 𝓝 (q : ℝ) :=
      mem_of_superset (isOpen_Ioo.mem_nhds hqI.1.2) hIo
    have hnhd : c.times ∈ 𝓝 (q : ℝ) := by
      rw [← nhdsWithin_eq_nhds.mpr hnI]
      exact hq.2
    have hev := X.eventually_windowRegularChart_slice_eq a hlt c hH hq.1 hnhd y
    have hc : Tendsto (fun r : Icc s₀ s₁ => (y, (r : ℝ))) (𝓝 q) (𝓝 (y, (q : ℝ))) :=
      (continuous_const.prodMk continuous_subtype_val).tendsto q
    filter_upwards [hc hev] with r hr
    exact hr (hab r.2).1
  let : PreconnectedSpace (Icc s₀ s₁) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  exact hloc.apply_eq_of_preconnectedSpace s t

/-! ## The comparison on one window -/

/-- **`Cl_rrm_RRstar_conv` (b) on one window, for any row radius `r_Rm` of solutions carrying the
translated row metrics** (Bamler III, l.4778–4791). On one window `(a, 0)` of one tail with its
`Setting`, let two families converge to the same limit point, which lies in `ℛ*`. Let `S k` be
any Ricci flow solutions on order-connected domains `D k` of the row manifolds whose metric at
`τ k + s` is the translated row metric at `s`, with every slab time `s` giving `τ k + s ∈ D k`
(for instance the original rows with `τ k = Tᵢ`, the slab rows with `τ k = 0`, or the rows
truncated at `Tᵢ`). If the curvature radii of `S k` along the first family tend to `v`, so do
those along the second. The uniform charts of Lemma 9.23 (`lemma923_chart_uniform_bounded`) and the
fixed worldlines of window-row charts give row distance tending to `0`
(`tendsto_edist_of_worldline`); the time gap tends to `0`; and `r_Rm` is `1`-Lipschitz in space
with `|∂_t r_Rm²| ≤ C(n)` (`curvatureRadius_liminf_limsup_eq_of_tendsto`). -/
theorem selbr_window_compare_of_smooth_gen [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    {a : ℝ} (ha : a < 0) {M : ℕ} (hlt : ∀ j, (Z (φ (j + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (X X' : ∀ o, (limitRowWindow Z φ R M a o).flow.SpaceTime) (h0 : X' none = X none)
    (hconv : (limitRowWindowCorrespondence Z φ R C M a).PointConvergesWithin
      (fun o => (X o).time) (fun o => (X o).point) (∅ ∩ Ioo a 0))
    (hconv' : (limitRowWindowCorrespondence Z φ R C M a).PointConvergesWithin
      (fun o => (X' o).time) (fun o => (X' o).point) (∅ ∩ Ioo a 0))
    (hsm : X none ∈ smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0)
      hS.ordConnected_times (limitRowWindow_nontrivial ha hlt hS) hS.regularPartsCompatible')
    {D : ℕ → DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : ∀ k, SolutionOn (I := 𝓘(ℝ, E)) (M := (Z (φ (k + M))).M) (D k))
    (hSol : ∀ k, IsSolutionOn (S k)) (hi : ∀ k, OrdConnected (D k).carrier)
    (hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular) (τ : ℕ → ℝ)
    (hmet : ∀ k s, (S k).base.metric (τ k + s) = (Z (φ (k + M))).shiftMetric s)
    (hD : ∀ k s, s ∈ Icc (Z (φ (k + M))).shiftStart 0 → τ k + s ∈ (D k).carrier)
    {v : ℝ≥0∞} (ht : Tendsto (fun k => curvatureRadius (S k) (X (some k)).point.val
      (τ k + ((X (some k)).time : ℝ))) atTop (𝓝 v)) :
    Tendsto (fun k => curvatureRadius (S k) (X' (some k)).point.val
      (τ k + ((X' (some k)).time : ℝ))) atTop (𝓝 v) := by
  obtain ⟨W, hW, hcharts⟩ := uniformChartAt_of_export
    (P := limitRowWindow Z φ R M a) (C := limitRowWindowCorrespondence Z φ R C M a)
    (J := ∅ ∩ Ioo a 0) _ _ _ (lemma923_chart_uniform_bounded hS _ _ _) (X none) hsm
    (limitRowWindow_htop (X none))
  have hext : ∀ (Xs : ∀ o, (limitRowWindow Z φ R M a o).flow.SpaceTime) (κ : ℕ → ℕ),
      (fun o : Option ℕ => Xs (o.map κ)) = extend
        (P := fun o : Option ℕ => limitRowWindow Z φ R M a (o.map κ))
        (Xs none) (fun k => Xs (some (κ k))) := by
    intro Xs κ
    funext o
    cases o <;> rfl
  have hprox : Tendsto (fun k => riemannianEDistOf ((Z (φ (k + M))).shiftMetric
      ((X (some k)).time : ℝ)) (X (some k)).point.val (X' (some k)).point.val) atTop (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    apply eventually_of_forall_subseq
    intro σ hσ
    obtain ⟨ns, hns, Q, hcover, hbelow⟩ := hcharts σ hσ
    have hm : StrictMono (σ ∘ ns) := hσ.comp hns
    obtain ⟨⟨p, t⟩, hpt⟩ := hcover (mem_of_mem_nhds hW)
    obtain ⟨s, hs, hts⟩ := hbelow (Q.lim.toSpaceTime (p, t)) ⟨(p, t), rfl⟩
    have hti := Q.mem_interior_times (hS.comp_strictMono hm) p t.2 (hS.fullyDefined none hs) hts
    have hx := (pointConvergesWithin_congr (hext X (σ ∘ ns)) _).mp (hconv.comp_strictMono hm)
    have hx' := (pointConvergesWithin_congr (hext X' (σ ∘ ns)) _).mp
      (hconv'.comp_strictMono hm)
    rw [h0, ← hpt] at hx'
    rw [← hpt] at hx
    have hd := tendsto_edist_of_worldline
      (P := fun o : Option ℕ => limitRowWindow Z φ R M a (o.map (σ ∘ ns)))
      (C := (limitRowWindowCorrespondence Z φ R C M a).reindex (Option.map (σ ∘ ns)))
      (M := fun k => (Z (φ ((σ ∘ ns) k + M))).M)
      (fun k (z : (limitRowWindow Z φ R M a (some ((σ ∘ ns) k))).flow.SpaceTime) =>
        (show (Z (φ ((σ ∘ ns) k + M))).M from z.point.val))
      (fun k t => riemannianEDistOf ((Z (φ ((σ ∘ ns) k + M))).shiftMetric t))
      (fun k t => riemannianEDistOf_comm _)
      (fun k t => riemannianEDistOf_triangle _)
      (fun k c t ht y z => rfl)
      (fun k c _ _ hab y s t => LimitRow.windowRegularChart_worldline _ a (hlt _) c
        (hS.hConcentrated (some ((σ ∘ ns) k))) hab y s t)
      Q p hti (fun k => X (some ((σ ∘ ns) k))) (fun k => X' (some ((σ ∘ ns) k))) hx hx'
    exact ⟨ns, hns, ENNReal.tendsto_nhds_zero.mp hd ε hε⟩
  have h1 : Tendsto (fun k => ((X (some k)).time : ℝ)) atTop (𝓝 ((X none).time : ℝ)) :=
    hconv.1
  have h2 : Tendsto (fun k => ((X' (some k)).time : ℝ)) atTop (𝓝 ((X' none).time : ℝ)) :=
    hconv'.1
  rw [h0] at h2
  have hgap : Tendsto (fun k => |(τ k + ((X' (some k)).time : ℝ)) -
      (τ k + ((X (some k)).time : ℝ))|) atTop (𝓝 0) := by
    have h := (h2.sub h1).abs
    rw [sub_self, abs_zero] at h
    refine h.congr fun k => ?_
    congr 1
    ring
  have hdist : Tendsto (fun k => riemannianEDistOf ((S k).base.metric
      (τ k + ((X (some k)).time : ℝ))) (X (some k)).point.val
      (X' (some k)).point.val) atTop (𝓝 0) := by
    refine hprox.congr fun k => ?_
    rw [hmet]
  obtain ⟨hli, hls⟩ := curvatureRadius_liminf_limsup_eq_of_tendsto S hSol hi hreg
    (fun k => (X (some k)).point.val) (fun k => (X' (some k)).point.val)
    (fun k => τ k + ((X' (some k)).time : ℝ))
    (fun k => τ k + ((X (some k)).time : ℝ))
    (Eventually.of_forall fun k => ⟨hD k _ (X' (some k)).time.2.1.1,
      hD k _ (X (some k)).time.2.1.1⟩) hgap hdist
  have hl1 : liminf (fun k => curvatureRadius (S k) (X' (some k)).point.val
      (τ k + ((X' (some k)).time : ℝ))) atTop = v := hli.symm.trans ht.liminf_eq
  have hl2 : limsup (fun k => curvatureRadius (S k) (X' (some k)).point.val
      (τ k + ((X' (some k)).time : ℝ))) atTop = v := hls.symm.trans ht.limsup_eq
  exact tendsto_of_liminf_eq_limsup hl1 hl2

/-- **`Cl_rrm_RRstar_conv` (b) on one window, original row radius**:
`selbr_window_compare_of_smooth_gen` for the original rows at `Tᵢ + t`. -/
theorem selbr_window_compare_of_smooth [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    {a : ℝ} (ha : a < 0) {M : ℕ} (hlt : ∀ j, (Z (φ (j + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (X X' : ∀ o, (limitRowWindow Z φ R M a o).flow.SpaceTime) (h0 : X' none = X none)
    (hconv : (limitRowWindowCorrespondence Z φ R C M a).PointConvergesWithin
      (fun o => (X o).time) (fun o => (X o).point) (∅ ∩ Ioo a 0))
    (hconv' : (limitRowWindowCorrespondence Z φ R C M a).PointConvergesWithin
      (fun o => (X' o).time) (fun o => (X' o).point) (∅ ∩ Ioo a 0))
    (hsm : X none ∈ smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0)
      hS.ordConnected_times (limitRowWindow_nontrivial ha hlt hS) hS.regularPartsCompatible')
    {v : ℝ≥0∞} (ht : Tendsto (fun k => selbrRowRadius Z (φ (k + M)) (X (some k)).point.val
      ((X (some k)).time : ℝ)) atTop (𝓝 v)) :
    Tendsto (fun k => selbrRowRadius Z (φ (k + M)) (X' (some k)).point.val
      ((X' (some k)).time : ℝ)) atTop (𝓝 v) :=
  selbr_window_compare_of_smooth_gen ha hlt hS X X' h0 hconv hconv' hsm
    (fun k => (Z (φ (k + M))).S) (fun k => (Z (φ (k + M))).isSolutionOn)
    (fun k => (Z (φ (k + M))).interval) (fun k => (Z (φ (k + M))).regular)
    (fun k => (Z (φ (k + M))).T) (fun _ s => (LimitRow.shiftMetric_apply _ s).symm)
    (fun k _ hs => (Z (φ (k + M))).T_add_mem_D hs) ht

/-! ## Shrinking the window of a limit-row family -/

/-- **A window family on a shorter window.** A family converging within the window `(a, 0)`
whose limit has time `> b ≥ a` gives a family converging within `(b, 0)` with the same limit
point, which agrees with the original family (time and point of the row manifold) for large
indices. Early points of time `≤ b` are replaced by points at the limit time
(`PointConvergesWithin.congr_eventually`), and then
`restrictCorrespondence_pointConvergesWithin_shrink` applies. -/
theorem selbr_window_shrink [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ)))
    {M : ℕ} {a b : ℝ} (hab : a ≤ b) (hlt : ∀ j, (Z (φ (j + M))).shiftStart < a)
    (X : ∀ o, (limitRowWindow Z φ R M a o).flow.SpaceTime)
    (hb : b < ((X none).time : ℝ))
    (hconv : (limitRowWindowCorrespondence Z φ R C M a).PointConvergesWithin
      (fun o => (X o).time) (fun o => (X o).point) (∅ ∩ Ioo a 0)) :
    ∃ X' : ∀ o, (limitRowWindow Z φ R M b o).flow.SpaceTime,
      (R.flow.restrictSpaceTimeEquiv inter_subset_right (X' none)).val =
        (R.flow.restrictSpaceTimeEquiv inter_subset_right (X none)).val ∧
      (limitRowWindowCorrespondence Z φ R C M b).PointConvergesWithin
        (fun o => (X' o).time) (fun o => (X' o).point) (∅ ∩ Ioo b 0) ∧
      ∀ᶠ k in atTop, ((X' (some k)).time : ℝ) = (X (some k)).time ∧
        (show (Z (φ (k + M))).M from (X' (some k)).point.val) = (X (some k)).point.val := by
  set t₀ : ℝ := ((X none).time : ℝ) with ht₀
  have ht₀w : t₀ ∈ Ioo a 0 := (X none).time.2.1.2
  have hmem : ∀ k, t₀ ∈ (limitRowWindow Z φ R M a (some k)).times := fun k =>
    ⟨⟨⟨(hlt k).le.trans ht₀w.1.le, ht₀w.2.le⟩, ht₀w⟩,
      (Z (φ (k + M))).slabPair_isFullyDefinedOn ⟨(hlt k).le.trans ht₀w.1.le, ht₀w.2.le⟩⟩
  let d : ∀ k, (limitRowWindow Z φ R M a (some k)).flow.SpaceTime := fun k =>
    ⟨⟨t₀, hmem k⟩, Classical.choice (MetricFlowPair.nonempty_slice _ ⟨t₀, hmem k⟩)⟩
  let Xt : ∀ o, (limitRowWindow Z φ R M a o).flow.SpaceTime := fun o =>
    match o with
    | none => X none
    | some k => if b < ((X (some k)).time : ℝ) then X (some k) else d k
  have htime : Tendsto (fun k => ((X (some k)).time : ℝ)) atTop (𝓝 t₀) := hconv.1
  have hev : ∀ᶠ k in atTop, b < ((X (some k)).time : ℝ) :=
    htime.eventually (lt_mem_nhds hb)
  have he : ∀ᶠ k in atTop, X (some k) = Xt (some k) := by
    filter_upwards [hev] with k hk
    exact (ite_eq_left hk).symm
  have hct := hconv.congr_eventually (y := Xt) rfl he
  have hXt : ∀ o, ((Xt o).time : ℝ) ∈ Ioo b 0 := by
    intro o
    cases o with
    | none => exact ⟨hb, ht₀w.2⟩
    | some k =>
      change ((if b < ((X (some k)).time : ℝ) then X (some k) else d k).time : ℝ) ∈ Ioo b 0
      split_ifs with h
      · exact ⟨h, (X (some k)).time.2.1.2.2⟩
      · exact ⟨hb, ht₀w.2⟩
  have hsub : Ioo b 0 ⊆ Ioo a 0 := Ioo_subset_Ioo_left hab
  have hsh := restrictCorrespondence_pointConvergesWithin_shrink (limitRowTail Z φ R M)
    (C.reindex (Option.map (fun k => k + M))) hsub (fun o => (Xt o).time) hXt
    (fun o => (Xt o).point) ∅ hct
  refine ⟨fun o => ⟨⟨(Xt o).time, ⟨⟨(Xt o).time.2.1.1, hXt o⟩, (Xt o).time.2.2⟩⟩,
    (Xt o).point⟩, rfl, hsh, ?_⟩
  filter_upwards [hev] with k hk
  have hk' : Xt (some k) = X (some k) := ite_eq_left hk
  exact ⟨congrArg (fun w : (limitRowWindow Z φ R M a (some k)).flow.SpaceTime =>
      (w.time : ℝ)) hk',
    congrArg (fun w : (limitRowWindow Z φ R M a (some k)).flow.SpaceTime =>
      (show (Z (φ (k + M))).M from w.point.val)) hk'⟩

/-! ## The comparison across windows -/

/-- **Child shape: a nonzero radius limit puts the limit in `ℛ*`** (`Cl_rrm_RRstar_conv` (a))
for a row radius `ρr`, on every window and tail with its `Setting`, along every strict
subsequence. -/
def SelbrStarOfNeZero [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (ρr : ∀ i : ℕ, (Z i).M → ℝ → ℝ≥0∞) : Prop :=
  ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (b : ℝ) (hb : b < 0) (N : ℕ)
    (hlt : ∀ j, (Z (φ (κ (j + N)))).shiftStart < b)
    (hS : Setting (limitRowWindow Z (φ ∘ κ) R N b)
      (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) N b)
      (∅ ∩ Ioo b 0) (bamlerHn (Module.finrank ℝ E)))
    (X : ∀ o, (limitRowWindow Z (φ ∘ κ) R N b o).flow.SpaceTime),
    (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) N
        b).PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) (∅ ∩ Ioo b 0) →
    ∀ v : ℝ≥0∞, v ≠ 0 →
    Tendsto (fun k => ρr (φ (κ (k + N))) (X (some k)).point.val ((X (some k)).time : ℝ))
      atTop (𝓝 v) →
    X none ∈ smoothSet
      (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) N b)
      (∅ ∩ Ioo b 0) hS.ordConnected_times (limitRowWindow_nontrivial hb hlt hS)
      hS.regularPartsCompatible'

/-- **Child shape: the comparison on one window at a point of `ℛ*`** (`Cl_rrm_RRstar_conv` (b)
on one window) for a row radius `ρr`. -/
def SelbrSameWindowCompare [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (ρr : ∀ i : ℕ, (Z i).M → ℝ → ℝ≥0∞) : Prop :=
  ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (b : ℝ) (hb : b < 0) (N : ℕ)
    (hlt : ∀ j, (Z (φ (κ (j + N)))).shiftStart < b)
    (hS : Setting (limitRowWindow Z (φ ∘ κ) R N b)
      (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) N b)
      (∅ ∩ Ioo b 0) (bamlerHn (Module.finrank ℝ E)))
    (X X' : ∀ o, (limitRowWindow Z (φ ∘ κ) R N b o).flow.SpaceTime),
    X' none = X none →
    (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) N
        b).PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) (∅ ∩ Ioo b 0) →
    (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) N
        b).PointConvergesWithin (fun o => (X' o).time) (fun o => (X' o).point)
        (∅ ∩ Ioo b 0) →
    X none ∈ smoothSet
      (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) N b)
      (∅ ∩ Ioo b 0) hS.ordConnected_times (limitRowWindow_nontrivial hb hlt hS)
      hS.regularPartsCompatible' →
    ∀ v : ℝ≥0∞,
    Tendsto (fun k => ρr (φ (κ (k + N))) (X (some k)).point.val ((X (some k)).time : ℝ))
      atTop (𝓝 v) →
    Tendsto (fun k => ρr (φ (κ (k + N))) (X' (some k)).point.val ((X' (some k)).time : ℝ))
      atTop (𝓝 v)

/-- `SelbrStarOfNeZero` for the original row radius (`selbr_mem_smoothSet_of_tendsto`). -/
theorem selbrStarOfNeZero_rowRadius [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) :
    SelbrStarOfNeZero Z φ R C (selbrRowRadius Z) :=
  fun _ hκ _ hb _ hlt hS X hc _ hv ht =>
    selbr_mem_smoothSet_of_tendsto hlim hZ hκ hb hlt hS X hc hv ht

/-- `SelbrSameWindowCompare` for the original row radius (`selbr_window_compare_of_smooth`). -/
theorem selbrSameWindowCompare_rowRadius [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} :
    SelbrSameWindowCompare Z φ R C (selbrRowRadius Z) :=
  fun _ _ _ hb _ hlt hS X X' h0 hc hc' hsm _ ht =>
    selbr_window_compare_of_smooth hb hlt hS X X' h0 hc hc' hsm ht

/-- **The window clause from one family with nonzero radius limit** (Bamler III,
`Cl_rrm_RRstar_conv` (a),(b), l.4777–4791). Along a strict subsequence `κ`, let `X` converge to
`z` on a window `(a, 0)` of a tail `M`, with radii `r_Rm` tending to `v ≠ 0`. Then the window
clause holds at `z` with value `v`. A family `X'` on another window `(a', 0)` and tail `M'` and
`X` are read on a common far tail (`selbr_window_reindex`) and on the common window
`(max a a', 0)` (`selbr_window_shrink`). There `v ≠ 0` puts the limit in `ℛ*`
(`SelbrStarOfNeZero`), and the comparison on one window (`SelbrSameWindowCompare`)
applies. -/
theorem selbr_windowConv_of_ne_zero [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) (ρr : ∀ i : ℕ, (Z i).M → ℝ → ℝ≥0∞)
    (hst : SelbrStarOfNeZero Z φ R C ρr) (hcore : SelbrSameWindowCompare Z φ R C ρr)
    {κ : ℕ → ℕ} (hκ : StrictMono κ) {z : R.flow.SpaceTime} {v : ℝ≥0∞} (hv : v ≠ 0) {a : ℝ} {M : ℕ}
    (hlt : ∀ j, (Z (φ (κ (j + M)))).shiftStart < a)
    (X : ∀ o, (limitRowWindow Z (φ ∘ κ) R M a o).flow.SpaceTime)
    (hX : (R.flow.restrictSpaceTimeEquiv inter_subset_right (X none)).val = z)
    (hconv : (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ)
      M a).PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) (∅ ∩ Ioo a 0))
    (ht : Tendsto (fun k => ρr (φ (κ (k + M))) (X (some k)).point.val
      ((X (some k)).time : ℝ)) atTop (𝓝 v)) :
    SelbrWindowConv Z φ R C ρr κ z v := by
  intro a' M' hlt' _ X' hX' hconv'
  have hza := selbr_window_time_mem X hX
  have hza' := selbr_window_time_mem X' hX'
  have hXt : ((X none).time : ℝ) = z.time :=
    congrArg (fun w : R.flow.SpaceTime => (w.time : ℝ)) hX
  have hXt' : ((X' none).time : ℝ) = z.time :=
    congrArg (fun w : R.flow.SpaceTime => (w.time : ℝ)) hX'
  have hb0 : max a a' < 0 := max_lt (hza.1.trans hza.2) (hza'.1.trans hza'.2)
  have hbz : max a a' < (z.time : ℝ) := max_lt hza.1 hza'.1
  obtain ⟨N₃, hN₃⟩ := IsLimitRowSlabLimit.exists_setting_restrict hlim
    (isLimitRowSlabLimit_subseq hZ hκ) (max a a')
  obtain ⟨hlt₃, hS₃⟩ := hN₃ (N₃ + M + M') (by omega)
  have hg : StrictMono fun k => k + (N₃ + M + M' - M) := fun _ _ h => Nat.add_lt_add_right h _
  obtain ⟨X₁, hX₁, hc₁, hr₁⟩ := selbr_window_reindex C ρr (κ' := κ)
    (M' := N₃ + M + M') hg (fun k => congrArg κ (by omega)) X hconv
  have hg' : StrictMono fun k => k + (N₃ + M + M' - M') := fun _ _ h =>
    Nat.add_lt_add_right h _
  obtain ⟨X₂, hX₂, hc₂, hr₂⟩ := selbr_window_reindex C ρr (κ' := κ)
    (M' := N₃ + M + M') hg' (fun k => congrArg κ (by omega)) X' hconv'
  have hlt₁ : ∀ j, (Z (φ (κ (j + (N₃ + M + M'))))).shiftStart < a := by
    intro j
    have h := hlt (j + (N₃ + M + M' - M))
    rwa [show j + (N₃ + M + M' - M) + M = j + (N₃ + M + M') by omega] at h
  have hlt₂ : ∀ j, (Z (φ (κ (j + (N₃ + M + M'))))).shiftStart < a' := by
    intro j
    have h := hlt' (j + (N₃ + M + M' - M'))
    rwa [show j + (N₃ + M + M' - M') + M' = j + (N₃ + M + M') by omega] at h
  obtain ⟨Y₁, hY₁, hd₁, he₁⟩ := selbr_window_shrink _ (le_max_left a a') hlt₁ X₁
    (by rw [hX₁, hXt]; exact hbz) hc₁
  obtain ⟨Y₂, hY₂, hd₂, he₂⟩ := selbr_window_shrink _ (le_max_right a a') hlt₂ X₂
    (by rw [hX₂, hXt']; exact hbz) hc₂
  have ht₁ : Tendsto (fun k => ρr (φ (κ (k + (N₃ + M + M'))))
      (Y₁ (some k)).point.val ((Y₁ (some k)).time : ℝ)) atTop (𝓝 v) := by
    have h := (ht.comp hg.tendsto_atTop).congr fun k => (hr₁ k).symm
    refine h.congr' ?_
    filter_upwards [he₁] with k hk
    exact (congrArg₂ (ρr (φ (κ (k + (N₃ + M + M'))))) hk.2 hk.1).symm
  have hsm := hst κ hκ _ hb0 _ hlt₃ hS₃ Y₁ hd₁ v hv ht₁
  have h0 : Y₂ none = Y₁ none := by
    apply (R.flow.restrictSpaceTimeEquiv inter_subset_right).injective
    apply Subtype.ext
    rw [hY₂, hY₁, hX₂, hX₁, hX', hX]
  have hfin := hcore κ hκ _ hb0 _ hlt₃ hS₃ Y₁ Y₂ h0 hd₁ hd₂ hsm v ht₁
  have h2 : Tendsto (fun k => ρr (φ (κ (k + (N₃ + M + M'))))
      (X₂ (some k)).point.val ((X₂ (some k)).time : ℝ)) atTop (𝓝 v) := by
    refine hfin.congr' ?_
    filter_upwards [he₂] with k hk
    exact congrArg₂ (ρr (φ (κ (k + (N₃ + M + M'))))) hk.2 hk.1
  have h3 := h2.congr fun k => hr₂ k
  refine (tendsto_add_atTop_iff_nat (N₃ + M + M' - M')).mp ?_
  exact h3

/-- **The window comparison over its two children** (Claim 15.17(a),(b) across windows). The
argument of `selbrCompare_of_starCompare`, with `selbr_windowConv_of_ne_zero` in place of the
star comparison: if the radii of `X'` do not tend to `v`, a subsequence has radii tending to
some `w ≠ v`; one of `v`, `w` is nonzero, and the corresponding family spreads its limit to
the other. -/
theorem selbrCompare_of_children [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) (ρr : ∀ i : ℕ, (Z i).M → ℝ → ℝ≥0∞)
    (hst : SelbrStarOfNeZero Z φ R C ρr) (hcore : SelbrSameWindowCompare Z φ R C ρr) :
    SelbrCompare Z φ R C ρr := by
  intro κ hκ z v a M hlt hS X hX hconv ht a' M' hlt' hS' X' hX' hconv'
  by_contra hnt
  obtain ⟨U, hU, hfr⟩ := not_tendsto_iff_exists_frequently_notMem.mp hnt
  obtain ⟨η₀, hη₀, hη₀U⟩ := extraction_of_frequently_atTop hfr
  obtain ⟨w, θ, hθ, hw⟩ := CompactSpace.tendsto_subseq (fun k => ρr
    (φ (κ (η₀ k + M'))) (X' (some (η₀ k))).point.val ((X' (some (η₀ k))).time : ℝ))
  have hwv : w ≠ v := by
    rintro rfl
    obtain ⟨k, hk⟩ := (hw.eventually hU).exists
    exact hη₀U (θ k) hk
  set η : ℕ → ℕ := η₀ ∘ θ with hη_def
  have hη : StrictMono η := hη₀.comp hθ
  set κ₂ : ℕ → ℕ := κ ∘ fun k => η k + M' with hκ₂_def
  have hκ₂ : StrictMono κ₂ := hκ.comp fun _ _ h => Nat.add_lt_add_right (hη h) M'
  have hZ₂ := isLimitRowSlabLimit_subseq hZ hκ₂
  obtain ⟨N₁, hN₁⟩ := IsLimitRowSlabLimit.exists_setting_restrict hlim hZ₂ a
  obtain ⟨N₂, hN₂⟩ := IsLimitRowSlabLimit.exists_setting_restrict hlim hZ₂ a'
  obtain ⟨hlt₁, hS₁⟩ := hN₁ (max N₁ M) (le_max_left _ _)
  obtain ⟨hlt₂, hS₂⟩ := hN₂ N₂ le_rfl
  have hge : ∀ k, M ≤ η (k + max N₁ M) := fun k =>
    (le_max_right N₁ M).trans ((Nat.le_add_left _ k).trans (hη.id_le _))
  have hg : StrictMono fun k => η (k + max N₁ M) + M' - M := by
    intro i j hij
    have h1 := hη (show i + max N₁ M < j + max N₁ M by omega)
    have h2 := hge i
    change η (i + max N₁ M) + M' - M < η (j + max N₁ M) + M' - M
    omega
  have hidx : ∀ k, κ₂ (k + max N₁ M) = κ ((η (k + max N₁ M) + M' - M) + M) := by
    intro k
    have h2 := hge k
    change κ (η (k + max N₁ M) + M') = _
    congr 1
    omega
  obtain ⟨X₁, hX₁, hc₁, hr₁⟩ := selbr_window_reindex C ρr (κ' := κ₂)
    (M' := max N₁ M) hg hidx X hconv
  have hg' : StrictMono fun k => η (k + N₂) := hη.comp fun _ _ h => Nat.add_lt_add_right h N₂
  obtain ⟨X₂, hX₂, hc₂, hr₂⟩ := selbr_window_reindex C ρr (κ' := κ₂)
    (M' := N₂) hg' (fun k => rfl) X' hconv'
  have ht₁ : Tendsto (fun k => ρr (φ (κ₂ (k + max N₁ M)))
      (X₁ (some k)).point.val ((X₁ (some k)).time : ℝ)) atTop (𝓝 v) :=
    (ht.comp hg.tendsto_atTop).congr fun k => (hr₁ k).symm
  have ht₂ : Tendsto (fun k => ρr (φ (κ₂ (k + N₂)))
      (X₂ (some k)).point.val ((X₂ (some k)).time : ℝ)) atTop (𝓝 w) :=
    (hw.comp (tendsto_add_atTop_nat N₂)).congr fun k => (hr₂ k).symm
  have hX₁z : (R.flow.restrictSpaceTimeEquiv inter_subset_right (X₁ none)).val = z := by
    rw [hX₁]
    exact hX
  have hX₂z : (R.flow.restrictSpaceTimeEquiv inter_subset_right (X₂ none)).val = z := by
    rw [hX₂]
    exact hX'
  rcases eq_or_ne v 0 with hv0 | hv0
  · have hw0 : w ≠ 0 := hv0 ▸ hwv
    have h := selbr_windowConv_of_ne_zero hlim hZ ρr hst hcore hκ₂ hw0 hlt₂ X₂ hX₂z hc₂ ht₂ a
      (max N₁ M) hlt₁ hS₁ X₁ hX₁z hc₁
    exact hwv (tendsto_nhds_unique h ht₁)
  · have h := selbr_windowConv_of_ne_zero hlim hZ ρr hst hcore hκ₂ hv0 hlt₁ X₁ hX₁z hc₁ ht₁ a'
      N₂ hlt₂ hS₂ X₂ hX₂z hc₂
    exact hwv (tendsto_nhds_unique ht₂ h)

/-- **The window comparison, original row radius** (`selbrCompare_of_children` over the proved
`selbrStarOfNeZero_rowRadius` and `selbrSameWindowCompare_rowRadius`). -/
theorem selbrCompare_rowRadius [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) :
    SelbrCompare Z φ R C (selbrRowRadius Z) :=
  selbrCompare_of_children hlim hZ _ (selbrStarOfNeZero_rowRadius hlim hZ)
    selbrSameWindowCompare_rowRadius

/-! ## Headlines -/

/-- **`Thm1528WindowStarCompareStatement`** (Bamler III, `Cl_rrm_RRstar_conv` (b),
l.4778–4791, across windows). It follows from the full window comparison
`selbrCompare_rowRadius`; the hypothesis that the limit lies in `ℛ*` is not needed, since a
nonzero radius limit puts the limit in `ℛ*` on every window (`Cl_rrm_RRstar_conv` (a)). -/
theorem thm1528WindowStarCompare : Thm1528WindowStarCompareStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ κ hκ z v a _ M hlt hS X hX hconv _ ht
  exact selbrCompare_rowRadius hlim hZ κ hκ z v a M hlt hS X hX hconv ht

/-- **`Thm1528WindowCompareStatement`** (Claim 15.17(a),(b) across windows, original row
radius). -/
theorem thm1528WindowCompare : Thm1528WindowCompareStatement.{u} E :=
  thm1528WindowCompare_of_starCompare thm1528WindowStarCompare

/-- **`Thm1528WindowPointSelectionStatement`** (`Cl_rrm_conv_pt`, l.4794–4810, in hereditary
window form), through `thm1528WindowPointSelection_of_starCompare`. -/
theorem thm1528WindowPointSelection : Thm1528WindowPointSelectionStatement.{u} E :=
  thm1528WindowPointSelection_of_starCompare thm1528WindowStarCompare

/-! ## The slab radius -/

/-- **A slab radius bound gives an original radius bound away from the slab ends.** If `r` is
below the slab radius at `(x, t)` and `[t - r², t + r²]` lies in the slab `[shiftStart, 0]`, then
`r` is admissible for the original row at `Tᵢ + t`: within time `r²` of `Tᵢ + t` the original
row times are the translated slab times, with the same metrics and curvature. -/
theorem selbr_ofReal_le_rowRadius_of_slab [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (i : ℕ) (x : (Z i).M)
    {t r : ℝ} (hr : 0 < r) (hlt : ENNReal.ofReal r < selbrSlabRadius Z R i x t)
    (hwin : Icc (t - r ^ 2) (t + r ^ 2) ⊆ Icc (Z i).shiftStart 0) :
    ENNReal.ofReal r ≤ selbrRowRadius Z i x t := by
  obtain ⟨-, hb⟩ := isCurvatureRadius_of_lt _ hr hlt
  refine le_iSup₂_of_le (f := fun r (_ : IsCurvatureRadius (Z i).S x ((Z i).T + t) r) =>
    ENNReal.ofReal r) r ⟨hr, fun s _ hst y hy => ?_⟩ le_rfl
  have habs := abs_le.mp hst
  have hs' : s - (Z i).T ∈ Icc (Z i).shiftStart 0 :=
    hwin ⟨by linarith [habs.1], by linarith [habs.2]⟩
  have hst' : |(s - (Z i).T) - t| ≤ r ^ 2 := by
    rw [show s - (Z i).T - t = s - ((Z i).T + t) by ring]
    exact hst
  have hm : ∀ w, (Z i).S.base.metric ((Z i).T + w) = (Z i).shiftMetric w :=
    fun w => ((Z i).shiftMetric_apply w).symm
  beta_reduce at hy
  rw [hm] at hy
  have h := hb (s - (Z i).T) hs' hst' y hy
  have hms : (Z i).S.base.metric s = (Z i).shiftMetric (s - (Z i).T) := by
    rw [← hm]
    congr 1
    ring
  simp only [SolutionFamily.rm04] at h ⊢
  rw [hms]
  exact h

/-- `SelbrStarOfNeZero` for the slab radius: a slab radius limit `v ≠ 0` at a limit time
`t(z) ∈ (b, 0)` bounds the original radius below by `ofReal ρ > 0` for large indices, with
`ρ² ≤ min((t(z) - b)/2, -t(z)/2)` (`selbr_ofReal_le_rowRadius_of_slab`), and the proved chart
realization `limitRowWindowChartRealization` applies. -/
theorem selbrStarOfNeZero_slabRadius [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) :
    SelbrStarOfNeZero Z φ R C (selbrSlabRadius Z R) := by
  intro κ hκ b hb N hlt hS X hconv v hv ht
  have htz : ((X none).time : ℝ) ∈ Ioo b 0 := (X none).time.2.1.2
  set tz : ℝ := ((X none).time : ℝ) with htz_def
  set c : ℝ := min ((tz - b) / 2) (-tz / 2) with hc_def
  have hcpos : 0 < c := lt_min (by linarith [htz.1]) (by linarith [htz.2])
  obtain ⟨r, -, hr0, hrv⟩ := ENNReal.lt_iff_exists_real_btwn.mp (pos_iff_ne_zero.mpr hv)
  have hr : 0 < r := ENNReal.ofReal_pos.mp hr0
  set ρ : ℝ := min r (Real.sqrt c) with hρ_def
  have hρ : 0 < ρ := lt_min hr (Real.sqrt_pos.mpr hcpos)
  have hρ2 : ρ ^ 2 ≤ c := by
    calc ρ ^ 2 ≤ Real.sqrt c ^ 2 := pow_le_pow_left₀ hρ.le (min_le_right _ _) 2
      _ = c := Real.sq_sqrt hcpos.le
  have hρv : ENNReal.ofReal ρ < v :=
    (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_lt hrv
  have hc1 : c ≤ (tz - b) / 2 := min_le_left _ _
  have hc2 : c ≤ -tz / 2 := min_le_right _ _
  have htime : Tendsto (fun k => ((X (some k)).time : ℝ)) atTop (𝓝 tz) := hconv.1
  have hev : ∀ᶠ k in atTop, ENNReal.ofReal ρ ≤ selbrRowRadius Z (φ (κ (k + N)))
      (X (some k)).point.val ((X (some k)).time : ℝ) := by
    filter_upwards [ht.eventually (lt_mem_nhds hρv), Metric.tendsto_nhds.mp htime c hcpos]
      with k hk hd
    rw [Real.dist_eq, abs_lt] at hd
    refine selbr_ofReal_le_rowRadius_of_slab Z R _ _ hρ hk fun w hw => ⟨?_, ?_⟩
    · linarith [hlt k, hw.1, hd.1]
    · linarith [hw.2, hd.2]
  have hpos : 0 < liminf (fun k => curvatureRadius (Z (φ (κ (k + N)))).S
      (limitRowWindowRowPoint Z (φ ∘ κ) R N b k (X (some k)))
      ((Z (φ (κ (k + N)))).T + (X (some k)).time)) atTop :=
    (ENNReal.ofReal_pos.mpr hρ).trans_le (le_liminf_of_le (by isBoundedDefault) hev)
  obtain ⟨r', α, hr', hα, hc⟩ := limitRowWindowChartRealization _ Z hlim (φ ∘ κ) R _
    (isLimitRowSlabLimit_subseq hZ hκ) b N hS X hconv hpos
  exact isSmoothAt_of_eventually_chart_bounds X hconv (limitRowWindow_htop (X none)) hr' hα hc

/-- `SelbrSameWindowCompare` for the slab radius: `selbr_window_compare_of_smooth_gen` for the
slab rows of `limitRowWindowNashSupportRow'`, with offset `0`. -/
theorem selbrSameWindowCompare_slabRadius [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} :
    SelbrSameWindowCompare Z φ R C (selbrSlabRadius Z R) := by
  intro κ _ b hb N hlt hS X X' h0 hc hc' hsm v ht
  have key := selbr_window_compare_of_smooth_gen hb hlt hS X X' h0 hc hc' hsm
    (fun k => (limitRowWindowNashSupportRow' Z id R 0 0
      (φ (κ (k + N)))).toNashSupportRow.solution)
    (fun k => (Z (φ (κ (k + N)))).shift_isRicciFlowOn.isSolutionOn_of_ordConnected
      ordConnected_Icc (Z (φ (κ (k + N)))).shiftStart_lt subset_rfl)
    (fun _ => ordConnected_Icc) (fun _ => subset_rfl) (fun _ => 0)
    (fun k s => by rw [zero_add]; rfl) (fun k s hs => by rw [zero_add]; exact hs)
    (v := v) (ht.congr fun k => by rw [zero_add]; rfl)
  exact key.congr fun k => by rw [zero_add]; rfl

/-- **`Thm1560WindowCompareStatement`** (Claim 15.17(a),(b) across windows, slab radius). -/
theorem thm1560WindowCompare : Thm1560WindowCompareStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ
  exact selbrCompare_of_children hlim hZ _ (selbrStarOfNeZero_slabRadius hlim hZ)
    selbrSameWindowCompare_slabRadius

/-- **`Thm1560WindowPointSelectionStatement`**, through `thm1560WindowPointSelection_of_compare`.
-/
theorem thm1560WindowPointSelection : Thm1560WindowPointSelectionStatement.{u} E :=
  thm1560WindowPointSelection_of_compare thm1560WindowCompare

end RicciFlow.Bamler.Structure
