/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box210Transport
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelPositiveSetting

/-! # `Box210IntrinsicGoodStatement` over one chartwise child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (a)
(l.5293–5302), with Bamler II, Theorem 9.21 (a), (c), (e), (f) in atlas form.

This is an add-only alternative to `box210IntrinsicGood_of_children` that avoids gluing the
chart maps into one continuous `ψ_k` on all of `G` (the frozen `Box210GoodTransportStatement`).
`box210IntrinsicGood_of_chartPiece` proves `Box210IntrinsicGoodStatement` over one child:

* `Box210ChartPieceStatement` (**Theorem 9.21 (a), (e), (f) on one atlas member, integrated**):
  for an atlas member `K`, a compact `Q` of its chart manifold, and `s = t(x_∞) - τ` interior to
  the chart times, for large `k` the stage image `G_k(Q) = φ^k_{t(x_k) - τ}(ψ_k(Q))` is
  measurable, `(1 - ε) ν(φ^∞_s(Q)) ≤ ν_k(G_k(Q))`, `f_{x_k}` is `ν_k`-integrable on `G_k(Q)`,
  and `|∫_{G_k(Q)} f_{x_k} dν_k - ∫_{φ^∞_s(Q)} f_{x_∞} dν| ≤ ε`.

Proof of the glue. The atlas (`exists_atlas_point`, `ns` chosen before `G`) puts each `y ∈ G`
in the slice image `O_y` of a member at the interior time `s`, an open set of the slice
(`isOpenEmbedding_slice_of_leftAccumulation`). `f` is continuous on `G` (chartwise continuity and
positivity of `K(x_∞; ·)`, Theorem 9.12 (f)), hence bounded by `M`. Finitely many `O_y` cover
`G`; `exists_disjoint_compact_pieces` gives disjoint compact `G_i ⊆ G ∩ O_i` with
`ν(G ∖ ⋃ G_i) ≤ η`. The child on each piece and the eventual disjointness of the stage images
(`ConvergenceChart.eventually_disjoint_shiftedImages`) give, with `G_k = ⋃ G_k(Q_i)`,
`ν_k(G_kᶜ) ≤ 1 - (1 - ε') ν(⋃ G_i) ≤ ν(Gᶜ) + ε' + η` and
`|∫_{G_k} f_k dν_k - ∫_G f dν| ≤ m ε' + M η`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Bamler.Entropy
open scoped ENNReal NNReal

namespace RicciFlow.Bamler.Structure

universe u v

/-- **Child (Theorem 9.21 (a), (e), (f) on one atlas member, integrated)** (Bamler II,
Theorem 9.21; Bamler III, l.5293–5302). In the setting of Section 9.4, let `K` be an atlas member,
`x_k → x_∞` within the correspondence, `τ > 0` with `s = t(x_∞) - τ` interior to the chart times
of `K`, and `Q` a compact set of the chart manifold. For every `ε > 0`, for large `k` (whenever
`t(x_k) - τ` is a stage time) the time `t(x_k) - τ` is a stage chart time, the stage image
`G_k = φ^k_{t(x_k) - τ}(ψ_k(Q))` is measurable, `(1 - ε) ν(φ^∞_s(Q)) ≤ ν_k(G_k)`, `f_{x_k}` is
`ν_k`-integrable on `G_k` and `|∫_{G_k} f_{x_k} dν_k - ∫_{φ^∞_s(Q)} f_{x_∞} dν| ≤ ε`, with
`ν`, `ν_k` the restricted measures `nashBaseMeasure` and `f` the integrands `nashIntegrand`.

*Why true.* By Theorem 9.12 (f) chartwise (`comap_kernel_eq_withDensity_regularPartHeatKernel`)
`ν = K_∞(x_∞; ·) dg^∞_s` on `φ^∞_s(Q)` and `ν_k = K_k(x_k; ·) dg^k_{t(x_k)-τ}` on the stage chart,
and both images lie in the regular parts. By the area formula for the injective local
diffeomorphism `ψ_k` (`eventually_embedding`) both quantities become integrals over `Q` against
`dg^∞_s`, with densities `(K_k ∘ ψ_k) J_k` and `K_∞`, where `J_k` is the volume density of
`ψ_k^* g^k_{t(x_k)-τ}` against `g^∞_s`. Theorem 9.21 (e) (`ConvergenceChart.heatKernel_tendsto`)
gives `K_k(x_k; ψ_k(·)) → K_∞(x_∞; ·)` locally uniformly on space-time, hence uniformly on
`Q × {t(x_k) - τ}` against `Q × {s}` by the joint continuity of the limit density; the metric line
of Theorem 9.21 (a) (`metric_tendsto`) and the smoothness of `g^∞` in time give `J_k → 1`
uniformly on `Q`. Since `K_∞ > 0` is bounded below on `Q`, the logarithms converge uniformly. -/
def Box210ChartPieceStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0},
    Setting P C J H → ∀ (K : ConvergenceChart P C J) (n : ℕ)
    (xInf : (P none).flow.SpaceTime) (xs : ∀ k, (P (some k)).flow.SpaceTime),
    C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J →
    ∀ (τ : ℝ) (hτ : 0 < τ) (hs : (xInf.time : ℝ) - τ ∈ interior K.lim.times)
      (Q : Set K.lim.Carrier), IsCompact Q → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ k in atTop, ∀ hk : 0 < τ ∧ ((xs k).time : ℝ) - τ ∈ (P (some k)).times,
      ∃ hkc : ((xs k).time : ℝ) - τ ∈ (K.chart k).times,
        MeasurableSet ((fun p => (K.chart k).slice ⟨_, hkc⟩ (K.toCarrier k p)) '' Q) ∧
        ENNReal.ofReal (1 - ε) *
            nashBaseMeasure (P none).flow xInf τ
              ⟨hτ, K.lim.times_subset (interior_subset hs)⟩
              (K.lim.slice ⟨_, interior_subset hs⟩ '' Q) ≤
          nashBaseMeasure (P (some k)).flow (xs k) τ hk
            ((fun p => (K.chart k).slice ⟨_, hkc⟩ (K.toCarrier k p)) '' Q) ∧
        IntegrableOn (nashIntegrand (P (some k)).flow n (xs k) τ hk)
          ((fun p => (K.chart k).slice ⟨_, hkc⟩ (K.toCarrier k p)) '' Q)
          (nashBaseMeasure (P (some k)).flow (xs k) τ hk) ∧
        |(∫ y in (fun p => (K.chart k).slice ⟨_, hkc⟩ (K.toCarrier k p)) '' Q,
              nashIntegrand (P (some k)).flow n (xs k) τ hk y
              ∂nashBaseMeasure (P (some k)).flow (xs k) τ hk) -
          ∫ y in K.lim.slice ⟨_, interior_subset hs⟩ '' Q,
              nashIntegrand (P none).flow n xInf τ
                ⟨hτ, K.lim.times_subset (interior_subset hs)⟩ y
              ∂nashBaseMeasure (P none).flow xInf τ
                ⟨hτ, K.lim.times_subset (interior_subset hs)⟩| ≤ ε

/-- **`Box210IntrinsicGoodStatement` over the chartwise child** (an add-only alternative to
`box210IntrinsicGood_of_children`). -/
theorem box210IntrinsicGood_of_chartPiece (hc : Box210ChartPieceStatement.{0, 0}) :
    Box210IntrinsicGoodStatement := by
  classical
  intro n _ Y₀ τ₀ Tinf L hS hIn t' x' hconv τ hτ hbase hnull σ hσ
  obtain ⟨ns, hns, hat⟩ := exists_atlas_point hS hS.ordConnected_times hIn
    hS.regularPartsCompatible' hσ
  refine ⟨ns, hns, fun G hGc hGR hGs ε hε => ?_⟩
  set ν := nashBaseMeasure L.flow ⟨t' none, x' none⟩ τ ⟨hτ, hbase⟩ with hν
  set f := nashIntegrand L.flow n ⟨t' none, x' none⟩ τ ⟨hτ, hbase⟩ with hf
  have := nashBaseMeasure_isFiniteMeasure L.flow ⟨t' none, x' none⟩ τ ⟨hτ, hbase⟩
  have hIl : ∀ t ∈ L.limit.times, ∃ r ∈ L.limit.times, r < t := by
    intro t ht
    rw [L.times_eq] at ht ⊢
    exact hS.leftOpen none t ht
  have hacc : IsLeftAccumulationTime L.limit.times ((t' none : ℝ) - τ) :=
    isLeftAccumulationTime_of_leftOpen (hS.ordConnected_times none) hIl hbase
  -- each point of `G` is a member point at the interior time `s`
  have hpt : ∀ y : G, ∃ K : ConvergenceChart
      (fun o => pairFamily L.toSmoothSeq Tinf L.limit (o.map (σ ∘ ns)))
      (L.C.reindex (Option.map (σ ∘ ns))) ∅,
      ∃ hsK : (t' none : ℝ) - τ ∈ interior K.lim.times, ∃ p : K.lim.Carrier,
        K.lim.slice ⟨_, interior_subset hsK⟩ p = y.1 := by
    rintro ⟨y, hy⟩
    obtain ⟨K, p, ⟨t, htm⟩, hpt, hti⟩ := hat _ (hGs y hy)
      ⟨t' none, L.limit.subset (t' none).2, by simp; linarith⟩
    have hts : t = (t' none : ℝ) - τ :=
      congrArg (fun z : L.flow.SpaceTime => (z.time : ℝ)) hpt
    subst hts
    exact ⟨K, hti, p, (K.lim.eq_slice_of_toSpaceTime_eq (t := ⟨_, htm⟩) hpt).2⟩
  choose K hsK p hp using hpt
  have hemb : ∀ i : G, IsOpenEmbedding ((K i).lim.slice ⟨_, interior_subset (hsK i)⟩) :=
    fun i => (K i).lim.isOpenEmbedding_slice_of_leftAccumulation _ hacc
  set O : G → Set (L.flow.Slice ⟨_, hbase⟩) :=
    fun i => range ((K i).lim.slice ⟨_, interior_subset (hsK i)⟩) with hO
  have hOo : ∀ i, IsOpen (O i) := fun i => (hemb i).isOpen_range
  -- `f` is continuous on `G`
  have hfc : ContinuousOn f G := by
    intro y hy
    apply ContinuousAt.continuousWithinAt
    set i : G := ⟨y, hy⟩
    have hsO : (t' none : ℝ) - τ ∈ (K i).lim.openTimes :=
      (K i).lim.mem_openTimes_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hsK i))
    have hlt : (t' none : ℝ) - τ < ((⟨t' none, x' none⟩ : L.flow.SpaceTime).time : ℝ) := by
      simp only
      linarith
    have hcont := (isChartDensityBefore_regularPartHeatKernel (hS.ordConnected_times none) hIl
      (⟨t' none, x' none⟩ : L.flow.SpaceTime) (K i).lim _ hsO hlt).1
    have hy' : (K i).lim.slice ⟨_, interior_subset (hsK i)⟩ (p i) ∈ G := by
      rw [hp i]
      exact hy
    have hreg := hGR hy'
    have hpos : 0 < L.flow.regularPartHeatKernel ⟨t' none, x' none⟩
        ((K i).lim.toSpaceTime (p i, ⟨_, hsO.1⟩)) :=
      hS.regularPartHeatKernel_pos none hreg hlt
    have hcf : ContinuousAt (f ∘ (K i).lim.slice ⟨_, interior_subset (hsK i)⟩) (p i) :=
      ((hcont.continuousAt.log hpos.ne').neg.sub continuousAt_const)
    have := ((hemb i).continuousAt_iff).1 hcf
    rw [hp i] at this
    exact this
  obtain ⟨M, hM⟩ := hGc.exists_bound_of_continuousOn hfc
  set M' := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hfM : ∀ y ∈ G, |f y| ≤ M' := fun y hy => by
    rw [← Real.norm_eq_abs]
    exact (hM y hy).trans (le_max_left _ _)
  have hGm : MeasurableSet G := hGc.isClosed.measurableSet
  have hνuniv : ν univ = 1 := by
    set κ := L.flow.kernel ⟨_, hbase⟩ (t' none) (sub_le_self _ hτ.le) (x' none) with hκ
    have hsub : (regularSlice L.flow ⟨_, hbase⟩)ᶜ ⊆
        {y | (⟨⟨_, hbase⟩, y⟩ : L.flow.SpaceTime) ∉
          smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible'} := by
      intro y hy hys
      exact hy (lemma923_chart_uniform_bounded hS hS.ordConnected_times hIn
        hS.regularPartsCompatible' _ hys
        ⟨t' none, L.limit.subset (t' none).2, by simp; linarith⟩).1
    have h0 : κ (regularSlice L.flow ⟨_, hbase⟩)ᶜ = 0 := measure_mono_null hsub hnull
    have hle : κ univ ≤ κ (regularSlice L.flow ⟨_, hbase⟩) := by
      calc κ univ ≤ κ (regularSlice L.flow ⟨_, hbase⟩) + κ (regularSlice L.flow ⟨_, hbase⟩)ᶜ := by
            rw [← union_compl_self (regularSlice L.flow ⟨_, hbase⟩)]
            exact measure_union_le _ _
        _ = _ := by rw [h0, add_zero]
    have : IsProbabilityMeasure κ := (L.flow.markov _ _ _).isProbabilityMeasure (x' none)
    rw [hν, nashBaseMeasure, Measure.restrict_apply_univ]
    change κ (regularSlice L.flow ⟨_, hbase⟩) = 1
    exact le_antisymm prob_le_one (by rw [← measure_univ (μ := κ)]; exact hle)
  have hνr : ν.real G + ν.real Gᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hGm, measureReal_def, hνuniv, ENNReal.toReal_one]
  have hνG1 : ν.real G ≤ 1 := by linarith [measureReal_nonneg (μ := ν) (s := Gᶜ)]
  -- finitely many chart images cover `G`; disjoint compact pieces
  obtain ⟨F, hF⟩ := hGc.elim_finite_subcover O hOo
    (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, p ⟨y, hy⟩, hp _⟩)
  set m : ℝ := (F.card : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  set ε' : ℝ := min (1 / 2) (ε / (2 * (m + 1))) with hε'
  have hε'0 : 0 < ε' := lt_min (by norm_num) (by positivity)
  have hε'1 : ε' ≤ 1 / 2 := min_le_left _ _
  have hε'm : m * ε' ≤ ε / 2 := by
    have h1 : m * ε' ≤ m * (ε / (2 * (m + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hm0
    have h2 : m * (ε / (2 * (m + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hε'2 : ε' ≤ ε / 2 := by
    have h1 : ε / (2 * (m + 1)) ≤ ε / 2 :=
      div_le_div_of_nonneg_left hε.le (by norm_num) (by nlinarith)
    exact (min_le_right _ _).trans h1
  set η : ℝ := min (ε / 2) (ε / (2 * (M' + 1))) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  have hη2 : η ≤ ε / 2 := min_le_left _ _
  have hMη : M' * η ≤ ε / 2 := by
    have h1 : M' * η ≤ M' * (ε / (2 * (M' + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hM'0
    have h2 : M' * (ε / (2 * (M' + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  obtain ⟨g, hgc, hgG, hgd, hgμ⟩ := exists_disjoint_compact_pieces ν O hOo F G hGc hF
    (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη0)
  have hgm : ∀ i, MeasurableSet (g i) := fun i => (hgc i).isClosed.measurableSet
  set Q : ∀ i : G, Set (K i).lim.Carrier :=
    fun i => (K i).lim.slice ⟨_, interior_subset (hsK i)⟩ ⁻¹' g i with hQ
  have hQc : ∀ i, IsCompact (Q i) := fun i =>
    (hemb i).isInducing.isCompact_preimage' (hgc i) (fun z hz => (hgG i hz).2)
  have hQim : ∀ i, (K i).lim.slice ⟨_, interior_subset (hsK i)⟩ '' Q i = g i := fun i =>
    image_preimage_eq_of_subset (fun z hz => (hgG i hz).2)
  -- the stage points and the child on each piece
  set xs : ∀ k, (pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).flow.SpaceTime :=
    fun k => ⟨t' (some (σ (ns k))), x' (some (σ (ns k)))⟩ with hxs
  have hconv' : (L.C.reindex (Option.map (σ ∘ ns))).PointConvergesWithin
      (fun o => (extend (P := fun o => pairFamily L.toSmoothSeq Tinf L.limit (o.map (σ ∘ ns)))
        (⟨t' none, x' none⟩ : L.flow.SpaceTime) xs o).time)
      (fun o => (extend (P := fun o => pairFamily L.toSmoothSeq Tinf L.limit (o.map (σ ∘ ns)))
        (⟨t' none, x' none⟩ : L.flow.SpaceTime) xs o).point) ∅ :=
    (pointConvergesWithin_congr (C := L.C.reindex (Option.map (σ ∘ ns)))
      (X := fun o => (⟨t' (o.map (σ ∘ ns)), x' (o.map (σ ∘ ns))⟩ :
        (pairFamily L.toSmoothSeq Tinf L.limit (o.map (σ ∘ ns))).flow.SpaceTime))
      (Y := extend (P := fun o => pairFamily L.toSmoothSeq Tinf L.limit (o.map (σ ∘ ns)))
        (⟨t' none, x' none⟩ : L.flow.SpaceTime) xs)
      (by funext o; cases o <;> rfl) ∅).1 (hconv.comp_strictMono (hσ.comp hns))
  have hS' := hS.comp_strictMono (hσ.comp hns)
  have hch := fun i (_ : i ∈ F) =>
    hc hS' (K i) n _ xs hconv' τ hτ (hsK i) (Q i) (hQc i) ε' hε'0
  have hev1 := (eventually_all_finset F).2 hch
  have hTt : Tendsto (fun k => ((t' (some k) : ℝ))) atTop (𝓝 (t' none : ℝ)) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  have hT : Tendsto (fun k => (t' (some (σ (ns k))) : ℝ) - τ) atTop
      (𝓝 ((t' none : ℝ) - τ)) :=
    (hTt.comp (hσ.comp hns).tendsto_atTop).sub_const τ
  have hev2 : ∀ᶠ k in atTop, ∀ i ∈ F, ∀ j ∈ F, i ≠ j →
      ∀ (ha : (t' (some (σ (ns k))) : ℝ) - τ ∈ ((K i).chart k).times)
        (hb : (t' (some (σ (ns k))) : ℝ) - τ ∈ ((K j).chart k).times),
        Disjoint ((fun q => ((K i).chart k).toSpaceTime ((K i).toCarrier k q, ⟨_, ha⟩)) '' Q i)
          ((fun q => ((K j).chart k).toSpaceTime ((K j).toCarrier k q, ⟨_, hb⟩)) '' Q j) := by
    refine (eventually_all_finset F).2 fun i hi => (eventually_all_finset F).2 fun j hj => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    refine (ConvergenceChart.eventually_disjoint_shiftedImages hS' (K i) (K j) (hsK i) (hsK j)
      hT (hQc i) (hQc j) ?_).mono fun _ h _ => h
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have hab' : (K j).lim.slice ⟨_, interior_subset (hsK j)⟩ b =
        (K i).lim.slice ⟨_, interior_subset (hsK i)⟩ a := by
      simp only [RegularChart.toSpaceTime, SpaceTime.mk.injEq, heq_eq_eq,
        true_and] at hab
      exact hab
    have hb' : (K i).lim.slice ⟨_, interior_subset (hsK i)⟩ a ∈ g j := hab' ▸ hb
    exact Set.disjoint_left.mp (hgd hi hj hij) ha hb'
  filter_upwards [hev1, hev2] with k h1 h2 hk'
  choose hkc hmeas hmass hint hbd using fun i (hi : i ∈ F) => h1 i hi hk'
  set νk := nashBaseMeasure (pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).flow
    ⟨t' (some (σ (ns k))), x' (some (σ (ns k)))⟩ τ hk' with hνk
  have := nashBaseMeasure_isFiniteMeasure
    (pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).flow
    ⟨t' (some (σ (ns k))), x' (some (σ (ns k)))⟩ τ hk'
  set E : G → Set ((pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).flow.Slice
      ⟨_, hk'.2⟩) := fun i =>
    if h : (t' (some (σ (ns k))) : ℝ) - τ ∈ ((K i).chart k).times then
      (fun q => ((K i).chart k).slice ⟨_, h⟩ ((K i).toCarrier k q)) '' Q i else ∅ with hEdef
  have hE : ∀ i (hi : i ∈ F),
      E i = (fun q => ((K i).chart k).slice ⟨_, hkc i hi⟩ ((K i).toCarrier k q)) '' Q i :=
    fun i hi => dite_eq_left (hkc i hi)
  have hEm : ∀ i ∈ F, MeasurableSet (E i) := fun i hi => by
    rw [hE i hi]
    exact hmeas i hi
  have hEd : (F : Set G).PairwiseDisjoint E := by
    intro i hi j hj hij
    simp only [Function.onFun]
    rw [hE i hi, hE j hj, Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    refine Set.disjoint_left.mp (h2 i hi j hj hij (hkc i hi) (hkc j hj)) ⟨a, ha, rfl⟩
      ⟨b, hb, ?_⟩
    simp only [RegularChart.toSpaceTime]
    exact congrArg (fun y => (⟨_, y⟩ :
      (pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).flow.SpaceTime)) hab
  set Gk := ⋃ i ∈ F, E i with hGk
  have hGkm : MeasurableSet Gk := Finset.measurableSet_biUnion F hEm
  set G' := ⋃ i ∈ F, g i with hG'
  have hG'G : G' ⊆ G := iUnion₂_subset fun i _ => (hgG i).trans inter_subset_left
  have hG'm : MeasurableSet G' := Finset.measurableSet_biUnion F fun i _ => hgm i
  refine ⟨Gk, hGkm, ?_, ?_⟩
  · have hk1 : νk univ ≤ 1 := by
      rw [hνk, nashBaseMeasure, Measure.restrict_apply_univ]
      exact prob_le_one
    have hlow : ENNReal.ofReal (1 - ε') * ν G' ≤ νk Gk := by
      rw [hG', hGk, measure_biUnion_finset hgd (fun i _ => hgm i),
        measure_biUnion_finset hEd hEm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have h := hmass i hi
      rw [hQim i] at h
      rw [hE i hi]
      exact h
    have hlowr : (1 - ε') * ν.real G' ≤ νk.real Gk := by
      have h := ENNReal.toReal_mono (measure_ne_top νk _) hlow
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at h
    have hk1r : νk.real Gk + νk.real Gkᶜ ≤ 1 := by
      rw [measureReal_add_measureReal_compl hGkm, measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])
    have hGd : ν.real (G \ G') ≤ η := by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal hη0.le hgμ
    have hGG' : ν.real G ≤ ν.real G' + ν.real (G \ G') := by
      calc ν.real G ≤ ν.real (G' ∪ G \ G') := measureReal_mono (fun x hx => by
            by_cases h : x ∈ G'
            · exact Or.inl h
            · exact Or.inr ⟨hx, h⟩)
        _ ≤ _ := measureReal_union_le _ _
    have hG'1 : ν.real G' ≤ 1 := (measureReal_mono hG'G).trans hνG1
    have hG'0 : 0 ≤ ν.real G' := measureReal_nonneg
    have hreal : νk.real Gkᶜ ≤ ν.real Gᶜ + ε := by
      nlinarith [mul_le_mul_of_nonneg_left hG'1 hε'0.le]
    calc νk Gkᶜ = ENNReal.ofReal (νk.real Gkᶜ) :=
          (ofReal_measureReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (ν.real Gᶜ + ε) := ENNReal.ofReal_le_ofReal hreal
      _ = ν Gᶜ + ENNReal.ofReal ε := by
          rw [ENNReal.ofReal_add measureReal_nonneg hε.le, ofReal_measureReal (measure_ne_top _ _)]
  · have hfi : ∀ i, IntegrableOn f (g i) ν := fun i =>
      ContinuousOn.integrableOn_compact (hgc i) (hfc.mono ((hgG i).trans inter_subset_left))
    have hGd' : IntegrableOn f (G \ G') ν :=
      (ContinuousOn.integrableOn_compact hGc hfc).mono_set sdiff_subset
    have hsk : (∫ y in Gk, nashIntegrand
        (pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).flow n
        ⟨t' (some (σ (ns k))), x' (some (σ (ns k)))⟩ τ hk' y ∂νk) =
        ∑ i ∈ F, ∫ y in E i, nashIntegrand
          (pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).flow n
          ⟨t' (some (σ (ns k))), x' (some (σ (ns k)))⟩ τ hk' y ∂νk :=
      integral_biUnion_finset F hEm hEd fun i hi => by
        rw [hE i hi]
        exact hint i hi
    have hs : (∫ y in G', f y ∂ν) = ∑ i ∈ F, ∫ y in g i, f y ∂ν :=
      integral_biUnion_finset F (fun i _ => hgm i) hgd fun i _ => hfi i
    have hGs' : (∫ y in G, f y ∂ν) = (∫ y in G', f y ∂ν) + ∫ y in G \ G', f y ∂ν := by
      conv_lhs => rw [← union_sdiff_cancel hG'G]
      exact setIntegral_union disjoint_sdiff_right (hGm.diff hG'm)
        ((ContinuousOn.integrableOn_compact hGc hfc).mono_set hG'G) hGd'
    have hrest : |∫ y in G \ G', f y ∂ν| ≤ M' * η := by
      rw [← Real.norm_eq_abs]
      refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
        (fun y hy => by rw [Real.norm_eq_abs]; exact hfM y hy.1)).trans ?_
      have hGd : ν.real (G \ G') ≤ η := by
        rw [measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal hη0.le hgμ
      exact mul_le_mul_of_nonneg_left hGd hM'0
    have hsum : |(∑ i ∈ F, ∫ y in E i, nashIntegrand
          (pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).flow n
          ⟨t' (some (σ (ns k))), x' (some (σ (ns k)))⟩ τ hk' y ∂νk) -
        ∑ i ∈ F, ∫ y in g i, f y ∂ν| ≤ m * ε' := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _i ∈ F, ε' := Finset.sum_le_sum fun i hi => by
            have h := hbd i hi
            rw [hQim i] at h
            rw [hE i hi]
            exact h
        _ = m * ε' := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsk, hGs']
    calc _ = |((∑ i ∈ F, ∫ y in E i, nashIntegrand
            (pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).flow n
            ⟨t' (some (σ (ns k))), x' (some (σ (ns k)))⟩ τ hk' y ∂νk) -
          ∑ i ∈ F, ∫ y in g i, f y ∂ν) - ∫ y in G \ G', f y ∂ν| := by
          rw [hs]
          congr 1
          ring
      _ ≤ _ := abs_sub _ _
      _ ≤ m * ε' + M' * η := add_le_add hsum hrest
      _ ≤ ε := by linarith

end RicciFlow.Bamler.Structure
