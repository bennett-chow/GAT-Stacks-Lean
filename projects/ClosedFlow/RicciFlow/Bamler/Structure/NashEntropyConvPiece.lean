/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box210BoundsLimit
import RicciFlow.Bamler.Structure.Box210ChartVolume

/-! # The limit side of Theorem 15.45 (a) in the general setting of Section 9.4

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (a),
l.5276–5302, with Bamler II, Theorem 9.21 in atlas form.

The proofs of `box210IntrinsicTight`, `continuousAt_nashIntegrand_of_smooth`,
`setLIntegral_le_of_rows` and `box210BoundsLimit_of_children` use the Subsection 2.3 limit
`L` only through the standing assumptions `Setting`. Here they are ported to an arbitrary family
`P` with correspondence `C`, window `W` and constant `H`, at an arbitrary point family `X`:

* `exists_compact_smooth_of_null`: compacts `G ⊆ R_s ∩ R*_s` exhaust `ν_{x;s}|_{R_s}` up to
  `ε`, under the null condition `ν_{x;s}(𝒮*_s) = 0`.
* `continuousAt_nashIntegrand_of_smooth'`: the integrand `f_x` is continuous at regular smooth
  points of the base slice.
* `setLIntegral_le_of_rows'`: the Fatou direction on a compact `G ⊆ R_s ∩ R*_s`.
* `nashBaseBounds_of_rows`: `NashBaseBounds` at `x_∞` from `NashBaseBounds` at the rows with one
  constant (l.5285–5291).

The chart layer (`chartPiece_lintegral_le`, `box210ChartVolume`) is already generic.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Bamler.Entropy
open scoped ENNReal NNReal

namespace RicciFlow.Bamler.Structure

universe u

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A} {W : Set ℝ} {H : ℝ≥0}

/-- **Inner regularity at the null condition**, in the general setting. -/
theorem exists_compact_smooth_of_null (hS : Setting P C W H)
    (hIn : ∀ o, (P o).times.Nontrivial) (x : (P none).flow.SpaceTime) (τ : ℝ) (hτ : 0 < τ)
    (hbase : (x.time : ℝ) - τ ∈ (P none).times)
    (hnull : (P none).flow.kernel ⟨_, hbase⟩ x.time (sub_le_self _ hτ.le) x.point
        {y | (⟨⟨_, hbase⟩, y⟩ : (P none).flow.SpaceTime) ∉
          smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0)
    (ε : ℝ) (hε : 0 < ε) : ∃ G : Set ((P none).flow.Slice ⟨_, hbase⟩), IsCompact G ∧
      G ⊆ regularSlice (P none).flow ⟨_, hbase⟩ ∧
      (∀ y ∈ G, (⟨⟨_, hbase⟩, y⟩ : (P none).flow.SpaceTime) ∈
        smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible') ∧
      nashBaseMeasure (P none).flow x τ ⟨hτ, hbase⟩ Gᶜ ≤ ENNReal.ofReal ε := by
  set ν := (P none).flow.kernel ⟨_, hbase⟩ x.time (sub_le_self _ hτ.le) x.point with hν
  set S : Set ((P none).flow.Slice ⟨_, hbase⟩) :=
    {y | (⟨⟨_, hbase⟩, y⟩ : (P none).flow.SpaceTime) ∉
      smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'} with hSdef
  set N := toMeasurable ν S with hN
  have hN0 : ν N = 0 := by rw [hN, measure_toMeasurable]; exact hnull
  have hSN : S ⊆ N := subset_toMeasurable ν S
  have hNm : MeasurableSet N := measurableSet_toMeasurable ν S
  have hε' : ENNReal.ofReal ε ≠ 0 := by simpa using hε
  obtain ⟨G, hGN, hGc, hGμ⟩ :=
    hNm.compl.exists_isCompact_sdiff_lt (μ := ν) (measure_ne_top ν _) hε'
  have hGs : ∀ y ∈ G, (⟨⟨_, hbase⟩, y⟩ : (P none).flow.SpaceTime) ∈
      smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible' := by
    intro y hy
    by_contra h
    exact hGN hy (hSN h)
  refine ⟨G, hGc, fun y hy => ?_, hGs, ?_⟩
  · exact (lemma923_chart_uniform_bounded hS hS.ordConnected_times hIn
      hS.regularPartsCompatible' _ (hGs y hy)
      ⟨x.time, (P none).subset x.time.2, by simp; linarith⟩).1
  · calc nashBaseMeasure (P none).flow x τ ⟨hτ, hbase⟩ Gᶜ ≤ ν Gᶜ :=
          Measure.restrict_le_self _
      _ ≤ ν (N ∪ Nᶜ \ G) := measure_mono fun y hy => by
          by_cases h : y ∈ N
          · exact Or.inl h
          · exact Or.inr ⟨h, hy⟩
      _ ≤ ν N + ν (Nᶜ \ G) := measure_union_le _ _
      _ ≤ ENNReal.ofReal ε := by rw [hN0, zero_add]; exact hGμ.le

/-- **The limit integrand is continuous at regular smooth points**, in the general setting. -/
theorem continuousAt_nashIntegrand_of_smooth' (hS : Setting P C W H)
    (hIn : ∀ o, (P o).times.Nontrivial) (n : ℕ) (x : (P none).flow.SpaceTime) (τ : ℝ)
    (hτ : 0 < τ) (hbase : (x.time : ℝ) - τ ∈ (P none).times)
    (y : (P none).flow.Slice ⟨_, hbase⟩) (hyR : y ∈ regularSlice (P none).flow ⟨_, hbase⟩)
    (hys : (⟨⟨_, hbase⟩, y⟩ : (P none).flow.SpaceTime) ∈
      smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible') :
    ContinuousAt (nashIntegrand (P none).flow n x τ ⟨hτ, hbase⟩) y := by
  obtain ⟨ns, -, hat⟩ := exists_atlas_point hS hS.ordConnected_times hIn
    hS.regularPartsCompatible' strictMono_id
  obtain ⟨K, p, ⟨t, htm⟩, hpt, hti⟩ := hat _ hys
    ⟨x.time, (P none).subset x.time.2, by simp; linarith⟩
  have hts : t = (x.time : ℝ) - τ :=
    congrArg (fun z : (P none).flow.SpaceTime => (z.time : ℝ)) hpt
  subst hts
  have hp : K.lim.slice ⟨_, htm⟩ p = y :=
    (K.lim.eq_slice_of_toSpaceTime_eq (t := ⟨_, htm⟩) hpt).2
  have hIl := (hS.ordConnected_leftOpen_times none).2
  have hacc : IsLeftAccumulationTime (P none).times ((x.time : ℝ) - τ) :=
    isLeftAccumulationTime_of_leftOpen (hS.ordConnected_times none) hIl hbase
  have hemb := K.lim.isOpenEmbedding_slice_of_leftAccumulation ⟨_, htm⟩ hacc
  have hsO : (x.time : ℝ) - τ ∈ K.lim.openTimes :=
    K.lim.mem_openTimes_of_mem_nhds (mem_interior_iff_mem_nhds.1 hti)
  have hlt : (x.time : ℝ) - τ < (x.time : ℝ) := by linarith
  have hcont := (isChartDensityBefore_regularPartHeatKernel (hS.ordConnected_times none) hIl
    x K.lim _ hsO hlt).1
  have hreg : K.lim.slice ⟨_, htm⟩ p ∈ regularSlice (P none).flow ⟨_, hbase⟩ := by
    rw [hp]
    exact hyR
  have hpos : 0 < (P none).flow.regularPartHeatKernel x
      (K.lim.toSpaceTime (p, ⟨_, hsO.1⟩)) :=
    hS.regularPartHeatKernel_pos none hreg hlt
  have hcf : ContinuousAt
      (nashIntegrand (P none).flow n x τ ⟨hτ, hbase⟩ ∘ K.lim.slice ⟨_, htm⟩) p :=
    ((hcont.continuousAt.log hpos.ne').neg.sub continuousAt_const)
  have := (hemb.continuousAt_iff).1 hcf
  rw [hp] at this
  exact this

/-- **The Fatou direction on a compact set of `R_s ∩ R*_s`**, in the general setting (the proof
of `setLIntegral_le_of_rows`). -/
theorem setLIntegral_le_of_rows' (hS : Setting P C W H) (hIn : ∀ o, (P o).times.Nontrivial)
    (n : ℕ) (X : ∀ o, (P o).flow.SpaceTime)
    (hconv : C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) W)
    (τ : ℝ) (hτ : 0 < τ) (hbase : ((X none).time : ℝ) - τ ∈ (P none).times)
    (ψ : ℝ → ℝ) (hψ : Continuous ψ) (β : ℝ≥0∞)
    (hrow : ∀ᶠ k in atTop,
      ∀ hk : 0 < τ ∧ (((X (some k)).time : ℝ) - τ ∈ (P (some k)).times),
      ∫⁻ y, ENNReal.ofReal (ψ (nashIntegrand (P (some k)).flow n (X (some k)) τ hk y))
        ∂nashBaseMeasure (P (some k)).flow (X (some k)) τ hk ≤ β)
    (G : Set ((P none).flow.Slice ⟨_, hbase⟩)) (hGc : IsCompact G)
    (hGR : G ⊆ regularSlice (P none).flow ⟨_, hbase⟩)
    (hGs : ∀ y ∈ G, (⟨⟨_, hbase⟩, y⟩ : (P none).flow.SpaceTime) ∈
      smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible') :
    ∫⁻ y in G,
        ENNReal.ofReal (ψ (nashIntegrand (P none).flow n (X none) τ ⟨hτ, hbase⟩ y))
      ∂nashBaseMeasure (P none).flow (X none) τ ⟨hτ, hbase⟩ ≤ β := by
  classical
  have hVol : Box210ChartVolumeLowerStatement.{u, u} :=
    box210ChartVolumeLower_of_chartVolume box210ChartVolume
  refine ENNReal.le_of_forall_pos_le_add fun e he _ => ?_
  have he' : (0 : ℝ) < e := he
  obtain ⟨ns, hns, hat⟩ := exists_atlas_point hS hS.ordConnected_times hIn
    hS.regularPartsCompatible' strictMono_id
  set ν := nashBaseMeasure (P none).flow (X none) τ ⟨hτ, hbase⟩ with hν
  set f := nashIntegrand (P none).flow n (X none) τ ⟨hτ, hbase⟩ with hf
  have := nashBaseMeasure_isFiniteMeasure (P none).flow (X none) τ ⟨hτ, hbase⟩
  have hIl := (hS.ordConnected_leftOpen_times none).2
  have hacc : IsLeftAccumulationTime (P none).times (((X none).time : ℝ) - τ) :=
    isLeftAccumulationTime_of_leftOpen (hS.ordConnected_times none) hIl hbase
  -- each point of `G` is a member point at the interior time `s`
  have hpt : ∀ y : G, ∃ K : ConvergenceChart
      (fun o => P (o.map (id ∘ ns)))
      (C.reindex (Option.map (id ∘ ns))) W,
      ∃ hsK : ((X none).time : ℝ) - τ ∈ interior K.lim.times, ∃ p : K.lim.Carrier,
        K.lim.slice ⟨_, interior_subset hsK⟩ p = y.1 := by
    rintro ⟨y, hy⟩
    obtain ⟨K, p, ⟨t, htm⟩, hpt, hti⟩ := hat _ (hGs y hy)
      ⟨(X none).time, (P none).subset (X none).time.2, by simp; linarith⟩
    have hts : t = ((X none).time : ℝ) - τ :=
      congrArg (fun z : (P none).flow.SpaceTime => (z.time : ℝ)) hpt
    subst hts
    exact ⟨K, hti, p, (K.lim.eq_slice_of_toSpaceTime_eq (t := ⟨_, htm⟩) hpt).2⟩
  choose K hsK p hp using hpt
  have hemb : ∀ i : G, IsOpenEmbedding ((K i).lim.slice ⟨_, interior_subset (hsK i)⟩) :=
    fun i => (K i).lim.isOpenEmbedding_slice_of_leftAccumulation _ hacc
  set O : G → Set ((P none).flow.Slice ⟨_, hbase⟩) :=
    fun i => range ((K i).lim.slice ⟨_, interior_subset (hsK i)⟩) with hO
  have hOo : ∀ i, IsOpen (O i) := fun i => (hemb i).isOpen_range
  -- `ψ ∘ f` is continuous, hence bounded, on `G`
  have hfc : ContinuousOn f G := fun y hy =>
    (continuousAt_nashIntegrand_of_smooth' hS hIn n (X none) τ hτ hbase y (hGR hy)
      (hGs y hy)).continuousWithinAt
  obtain ⟨M, hM⟩ := hGc.exists_bound_of_continuousOn (hψ.comp_continuousOn hfc)
  set M' := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hfM : ∀ y ∈ G, ψ (f y) ≤ M' := fun y hy => by
    have h := hM y hy
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (le_max_left _ _))
  -- finitely many chart images cover `G`; disjoint compact pieces
  obtain ⟨F, hF⟩ := hGc.elim_finite_subcover O hOo
    (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, p ⟨y, hy⟩, hp _⟩)
  set m : ℝ := (F.card : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  set ε' : ℝ := e / (2 * (m + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hε'm : m * ε' ≤ e / 2 := by
    have h1 : ε' * (2 * (m + 1)) = e := by rw [hε']; field_simp
    nlinarith
  set η : ℝ := e / (2 * (M' + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hMη : M' * η ≤ e / 2 := by
    have h1 : η * (2 * (M' + 1)) = e := by rw [hη]; field_simp
    nlinarith
  obtain ⟨g, hgc, hgG, hgd, hgμ⟩ := exists_disjoint_compact_pieces ν O hOo F G hGc hF
    (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη0)
  have hgm : ∀ i, MeasurableSet (g i) := fun i => (hgc i).isClosed.measurableSet
  set Q : ∀ i : G, Set (K i).lim.Carrier :=
    fun i => (K i).lim.slice ⟨_, interior_subset (hsK i)⟩ ⁻¹' g i with hQ
  have hQc : ∀ i, IsCompact (Q i) := fun i =>
    (hemb i).isInducing.isCompact_preimage' (hgc i) (fun z hz => (hgG i hz).2)
  have hQim : ∀ i, (K i).lim.slice ⟨_, interior_subset (hsK i)⟩ '' Q i = g i := fun i =>
    image_preimage_eq_of_subset (fun z hz => (hgG i hz).2)
  -- the stage points and the piece estimate on each piece
  set xs : ∀ k, (P (some (id (ns k)))).flow.SpaceTime := fun k => X (some (id (ns k))) with hxs
  have hconv' : (C.reindex (Option.map (id ∘ ns))).PointConvergesWithin
      (fun o => (extend (P := fun o => P (o.map (id ∘ ns)))
        (X none) xs o).time)
      (fun o => (extend (P := fun o => P (o.map (id ∘ ns)))
        (X none) xs o).point) W :=
    (pointConvergesWithin_congr (C := C.reindex (Option.map (id ∘ ns)))
      (X := fun o => X (o.map (id ∘ ns)))
      (Y := extend (P := fun o => P (o.map (id ∘ ns)))
        (X none) xs)
      (by funext o; cases o <;> rfl) W).1 (hconv.comp_strictMono (strictMono_id.comp hns))
  have hS' := hS.comp_strictMono (strictMono_id.comp hns)
  have hch := fun i (_ : i ∈ F) =>
    chartPiece_lintegral_le hVol hS' (K i) n _ xs hconv' τ hτ (hsK i) (Q i) (hQc i) ψ hψ ε'
      hε'0
  have hev1 := (eventually_all_finset F).2 hch
  have hTt : Tendsto (fun k => (((X (some k)).time : ℝ))) atTop (𝓝 ((X none).time : ℝ)) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  have hT : Tendsto (fun k => ((X (some (id (ns k)))).time : ℝ) - τ) atTop
      (𝓝 (((X none).time : ℝ) - τ)) :=
    (hTt.comp (strictMono_id.comp hns).tendsto_atTop).sub_const τ
  have hev2 : ∀ᶠ k in atTop, ∀ i ∈ F, ∀ j ∈ F, i ≠ j →
      ∀ (ha : ((X (some (id (ns k)))).time : ℝ) - τ ∈ ((K i).chart k).times)
        (hb : ((X (some (id (ns k)))).time : ℝ) - τ ∈ ((K j).chart k).times),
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
  have hev3 := hns.tendsto_atTop.eventually hrow
  have hev4 := hns.tendsto_atTop.eventually
    (eventually_sub_sq_mem_times hS X hbase hTt hτ.le)
  obtain ⟨k, h1, h2, h3, h4⟩ := (hev1.and (hev2.and (hev3.and hev4))).exists
  have hk' : 0 < τ ∧ (((X (some (id (ns k)))).time : ℝ) - τ ∈
      (P (some (id (ns k)))).times) := ⟨hτ, h4.1⟩
  choose hkc hmeas hbd using fun i (hi : i ∈ F) => h1 i hi hk'
  set νk := nashBaseMeasure (P (some (id (ns k)))).flow (X (some (id (ns k)))) τ hk' with hνk
  set fk := nashIntegrand (P (some (id (ns k)))).flow n (X (some (id (ns k)))) τ hk' with hfk
  set E : G → Set ((P (some (id (ns k)))).flow.Slice ⟨_, hk'.2⟩) := fun i =>
    if h : ((X (some (id (ns k)))).time : ℝ) - τ ∈ ((K i).chart k).times then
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
      (P (some (id (ns k)))).flow.SpaceTime)) hab
  set G' := ⋃ i ∈ F, g i with hG'
  have hG'm : MeasurableSet G' := Finset.measurableSet_biUnion F fun i _ => hgm i
  set φ : (P none).flow.Slice ⟨_, hbase⟩ → ℝ≥0∞ := fun y => ENNReal.ofReal (ψ (f y))
    with hφ
  set φk := fun y => ENNReal.ofReal (ψ (fk y)) with hφk
  have hpieces : ∫⁻ y in G', φ y ∂ν ≤ β + ENNReal.ofReal (m * ε') := by
    rw [hG', lintegral_biUnion_finset hgd (fun i _ => hgm i)]
    calc ∑ i ∈ F, ∫⁻ y in g i, φ y ∂ν
        ≤ ∑ i ∈ F, (∫⁻ y in E i, φk y ∂νk + ENNReal.ofReal ε') :=
          Finset.sum_le_sum fun i hi => by
            have h := hbd i hi
            rw [hQim i] at h
            rw [hE i hi]
            exact h
      _ = ∫⁻ y in ⋃ i ∈ F, E i, φk y ∂νk + ENNReal.ofReal (m * ε') := by
          rw [Finset.sum_add_distrib, lintegral_biUnion_finset hEd hEm, Finset.sum_const,
            nsmul_eq_mul, hm, ENNReal.ofReal_mul hm0, ENNReal.ofReal_natCast]
      _ ≤ β + ENNReal.ofReal (m * ε') := by
          gcongr
          exact setLIntegral_le_lintegral _ _ |>.trans (h3 hk')
  have hrest : ∫⁻ y in G \ G', φ y ∂ν ≤ ENNReal.ofReal (M' * η) := by
    calc ∫⁻ y in G \ G', φ y ∂ν ≤ ∫⁻ _ in G \ G', ENNReal.ofReal M' ∂ν :=
          lintegral_mono_ae ((ae_restrict_iff' (hGc.isClosed.measurableSet.diff hG'm)).2
            (Eventually.of_forall fun y hy => ENNReal.ofReal_le_ofReal (hfM y hy.1)))
      _ = ENNReal.ofReal M' * ν (G \ G') := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal M' * ENNReal.ofReal η := by gcongr
      _ = ENNReal.ofReal (M' * η) := (ENNReal.ofReal_mul hM'0).symm
  calc ∫⁻ y in G, φ y ∂ν ≤ ∫⁻ y in G' ∪ G \ G', φ y ∂ν :=
        lintegral_mono_set fun y hy => by
          by_cases h : y ∈ G'
          · exact Or.inl h
          · exact Or.inr ⟨hy, h⟩
    _ ≤ ∫⁻ y in G', φ y ∂ν + ∫⁻ y in G \ G', φ y ∂ν := lintegral_union_le _ _ _
    _ ≤ β + ENNReal.ofReal (m * ε') + ENNReal.ofReal (M' * η) := add_le_add hpieces hrest
    _ ≤ β + e := by
        have hp1 : 0 ≤ m * ε' := mul_nonneg hm0 hε'0.le
        have hp2 : 0 ≤ M' * η := mul_nonneg hM'0 hη0.le
        rw [add_assoc, ← ENNReal.ofReal_add hp1 hp2]
        gcongr
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Passage of the bounds to the limit**, in the general setting (the proof of
`box210BoundsLimit_of_children`, l.5285–5291): rows with `NashBaseBounds` at one `B ≥ 0` give
`NashBaseBounds` at `x_∞` with the same `B`, under the null condition. -/
theorem nashBaseBounds_of_rows (hS : Setting P C W H) (hIn : ∀ o, (P o).times.Nontrivial)
    (n : ℕ) (X : ∀ o, (P o).flow.SpaceTime)
    (hconv : C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) W)
    (τ : ℝ) (hτ : 0 < τ) (hbase : ((X none).time : ℝ) - τ ∈ (P none).times)
    (hnull : (P none).flow.kernel ⟨_, hbase⟩ (X none).time (sub_le_self _ hτ.le) (X none).point
        {y | (⟨⟨_, hbase⟩, y⟩ : (P none).flow.SpaceTime) ∉
          smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0)
    (B : ℝ) (hB0 : 0 ≤ B)
    (hrow : ∀ᶠ k in atTop,
      ∀ hk : 0 < τ ∧ (((X (some k)).time : ℝ) - τ ∈ (P (some k)).times),
        NashBaseBounds (P (some k)).flow n (X (some k)) τ hk B) :
    NashBaseBounds (P none).flow n (X none) τ ⟨hτ, hbase⟩ B := by
  set ν := nashBaseMeasure (P none).flow (X none) τ ⟨hτ, hbase⟩ with hν
  set f := nashIntegrand (P none).flow n (X none) τ ⟨hτ, hbase⟩ with hf
  -- the compact exhaustion
  have ht := fun j : ℕ => exists_compact_smooth_of_null hS hIn (X none) τ hτ hbase hnull
    (1 / ((j : ℝ) + 1)) (by positivity)
  choose Gj hGc hGR hGs hGm using ht
  set H : ℕ → Set ((P none).flow.Slice ⟨_, hbase⟩) := accumulate Gj with hH
  have hHc : ∀ j, IsCompact (H j) := isCompact_accumulate hGc
  have hHm : ∀ j, MeasurableSet (H j) := fun j => (hHc j).isClosed.measurableSet
  have hHmono : Monotone H := monotone_accumulate
  have hHR : ∀ j, H j ⊆ regularSlice (P none).flow ⟨_, hbase⟩ := fun j y hy => by
    obtain ⟨i, -, hi⟩ := mem_accumulate.1 hy
    exact hGR i hi
  have hHs : ∀ j, ∀ y ∈ H j, (⟨⟨_, hbase⟩, y⟩ : (P none).flow.SpaceTime) ∈
      smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible' := fun j y hy => by
    obtain ⟨i, -, hi⟩ := mem_accumulate.1 hy
    exact hGs i y hi
  set U := ⋃ j, H j with hUdef
  have hUnull : ν Uᶜ = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε from hε)
    rw [zero_add]
    calc ν Uᶜ ≤ ν (Gj j)ᶜ := measure_mono (compl_subset_compl.2 fun y hy =>
          mem_iUnion.2 ⟨j, subset_accumulate hy⟩)
      _ ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1)) := hGm j
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hj.le
      _ = ε := ENNReal.ofReal_coe_nnreal
  have hUm : MeasurableSet U := MeasurableSet.iUnion hHm
  have hνU : ν.restrict U = ν := Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hUnull)
  -- continuity and measurability of the integrand
  have hfU : ContinuousOn f U := fun y hy => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    exact (continuousAt_nashIntegrand_of_smooth' hS hIn n (X none) τ hτ hbase y (hHR j hj)
      (hHs j y hj)).continuousWithinAt
  have hfm : AEStronglyMeasurable f ν := by
    rw [← hνU]
    exact hfU.aestronglyMeasurable hUm
  have hbound : ∀ (ψ : ℝ → ℝ), Continuous ψ → ∀ β : ℝ≥0∞,
      (∀ᶠ k in atTop,
        ∀ hk : 0 < τ ∧ (((X (some k)).time : ℝ) - τ ∈ (P (some k)).times),
        ∫⁻ y, ENNReal.ofReal (ψ (nashIntegrand (P (some k)).flow n (X (some k)) τ hk y))
          ∂nashBaseMeasure (P (some k)).flow (X (some k)) τ hk ≤ β) →
      ∫⁻ y, ENNReal.ofReal (ψ (f y)) ∂ν ≤ β := fun ψ hψ β hr =>
    lintegral_le_of_monotone_exhaustion _ H hHm hHmono hUnull fun j =>
      setLIntegral_le_of_rows' hS hIn n X hconv τ hτ hbase ψ hψ β hr (H j) (hHc j)
        (hHR j) (hHs j)
  -- the floor
  have hfloor : ∫⁻ y, ENNReal.ofReal (max (-B - f y) 0) ∂ν ≤ 0 := by
    refine hbound (fun x => max (-B - x) 0)
      ((continuous_const.sub continuous_id).max continuous_const) 0 ?_
    filter_upwards [hrow] with k hk
    intro hk'
    obtain ⟨h1, -, -⟩ := hk hk'
    refine (lintegral_congr_ae (h1.mono fun y hy => ?_)).trans_le (le_of_eq lintegral_zero)
    rw [max_eq_right (by linarith), ENNReal.ofReal_zero]
  have hexp : ∫⁻ y, ENNReal.ofReal (Real.exp (f y / 2)) ∂ν ≤ ENNReal.ofReal B := by
    refine hbound (fun x => Real.exp (x / 2))
      (Real.continuous_exp.comp (continuous_id.div_const 2)) _ ?_
    filter_upwards [hrow] with k hk
    intro hk'
    obtain ⟨-, h2, h3⟩ := hk hk'
    rw [← ofReal_integral_eq_lintegral_ofReal h2
      (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal h3
  have hnn : 0 ≤ᵐ[ν] fun y => Real.exp (f y / 2) := ae_of_all _ fun _ => (Real.exp_pos _).le
  have hgm : AEStronglyMeasurable (fun y => Real.exp (f y / 2)) ν :=
    (Real.continuous_exp.comp (continuous_id.div_const 2)).comp_aestronglyMeasurable hfm
  refine ⟨?_, ⟨hgm, (hasFiniteIntegral_iff_ofReal hnn).2
    (hexp.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  · have hm : AEMeasurable (fun y => ENNReal.ofReal (max (-B - f y) 0)) ν :=
      ((continuous_const.sub continuous_id).max continuous_const).comp_aestronglyMeasurable hfm
        |>.aemeasurable.ennreal_ofReal
    have h0 := (lintegral_eq_zero_iff' hm).1 (le_antisymm hfloor bot_le)
    filter_upwards [h0] with y hy
    have h1 : max (-B - f y) 0 ≤ 0 := ENNReal.ofReal_eq_zero.1 hy
    linarith [le_max_left (-B - f y) 0]
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hgm]
    exact ENNReal.toReal_le_of_le_ofReal hB0 hexp

end RicciFlow.Bamler.Structure
