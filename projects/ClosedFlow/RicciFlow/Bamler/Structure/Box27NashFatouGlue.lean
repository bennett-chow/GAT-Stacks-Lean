/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box27NashFatouPiece
import RicciFlow.Bamler.Structure.Box210BoundsLimitGlue

/-! # The Fatou direction on a compact set of `R*_s`, for the distinguished conjugate heat flows

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (a),
l.5285–5291, with `ν_{x'_∞} = μ_∞` (l.646–648, l.669–670), through Bamler II, Theorem 9.21 in
atlas form.

* `continuousAt_nonterminalDensity_of_smooth`: the density `v_∞ = nonterminalDensity` of the
  limit conjugate heat flow is continuous and positive at every point of `R*_s`, `s` non-terminal.
* `setLIntegralConj_le_of_rows`: if for large `k` the row integrals
  `∫ ψ(-log v_k - c) dμ_{k,s}` are at most `β`, then `∫_G ψ(-log v_∞ - c) dμ_{∞,s} ≤ β` for
  every compact `G ⊆ R*_s` and continuous `ψ`. The glue of `setLIntegral_le_of_rows`, at the
  constant times `s`, with `chartPieceConj_lintegral_le` on each piece.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped ENNReal NNReal

namespace RicciFlow.Bamler.Structure

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{0} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{0, 0} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **The limit density is continuous and positive at the points of a chart slice.** For a
regular chart `φ` of the limit flow and a non-terminal time `s ∈ φ.openTimes`, the density
`v_∞` is continuous (as a function on the slice) and positive at `φ_s(p)`. -/
theorem continuousAt_pos_nonterminalDensity_slice {H : ℝ≥0} (hS : Setting P C J H)
    (φ : (P none).flow.RegularChart) {s : ℝ} (hsO : s ∈ φ.openTimes)
    (hsm : ¬ IsGreatest (P none).times s) (p : φ.Carrier) :
    ContinuousAt (fun y => nonterminalDensity (hS.ordConnected_times none) (P none).conjugate
        ⟨⟨s, φ.times_subset hsO.1⟩, y⟩) (φ.slice ⟨s, hsO.1⟩ p) ∧
      0 < nonterminalDensity (hS.ordConnected_times none) (P none).conjugate
        ⟨⟨s, φ.times_subset hsO.1⟩, φ.slice ⟨s, hsO.1⟩ p⟩ := by
  have hIl : ∀ t ∈ (P none).times, ∃ r ∈ (P none).times, r < t := by
    rw [(P none).subset.antisymm (hS.fullyDefined none)]
    exact hS.leftOpen none
  have hsI : s ∈ (P none).times := φ.times_subset hsO.1
  have hacc : IsLeftAccumulationTime (P none).times s :=
    isLeftAccumulationTime_of_leftOpen (hS.ordConnected_times none) hIl hsI
  have hemb := φ.isOpenEmbedding_slice_of_leftAccumulation ⟨s, hsO.1⟩ hacc
  have hc := continuous_nonterminalDensity (hS.ordConnected_times none) (P none).conjugate φ hsO
    hsm
  have hlater : ∃ r ∈ (P none).times, s < r := (mem_nonterminalTimes_iff.2 ⟨hsI, hsm⟩).2
  refine ⟨(hemb.continuousAt_iff).1 hc.continuousAt, ?_⟩
  exact nonterminalDensity_pos_of_mem_regularPart (P none) (hS.ordConnected_times none)
    ⟨φ, hsO.2, (p, ⟨s, hsO.1⟩), rfl⟩ (hIl s hsI) hlater

/-- **The Fatou direction on a compact set of `R*_s`, for the distinguished conjugate heat
flows.** See the module docstring. -/
theorem setLIntegralConj_le_of_rows (hVol : Box210ChartVolumeLowerStatement.{0, 0}) {H : ℝ≥0}
    (hS : Setting P C J H) (hIn : ∀ o, (P o).times.Nontrivial) {s : ℝ}
    (hsI : s ∈ (P none).times) (hsm : ∀ o, ¬ IsGreatest (P o).times s)
    (ψ : ℝ → ℝ) (hψ : Continuous ψ) (cn : ℝ) (β : ℝ≥0∞)
    (hrow : ∀ᶠ k in atTop, ∀ hk : s ∈ (P (some k)).times,
      ∫⁻ y, ENNReal.ofReal (ψ (-Real.log (nonterminalDensity (hS.ordConnected_times (some k))
          (P (some k)).conjugate ⟨⟨s, hk⟩, y⟩) - cn))
        ∂((P (some k)).conjugate.probability ⟨s, hk⟩ : Measure _) ≤ β)
    (G : Set ((P none).flow.Slice ⟨s, hsI⟩)) (hGc : IsCompact G)
    (hGs : ∀ y ∈ G, (⟨⟨s, hsI⟩, y⟩ : (P none).flow.SpaceTime) ∈
      smoothSet C J hS.ordConnected_times hIn hS.regularPartsCompatible') :
    ∫⁻ y in G, ENNReal.ofReal (ψ (-Real.log (nonterminalDensity (hS.ordConnected_times none)
        (P none).conjugate ⟨⟨s, hsI⟩, y⟩) - cn))
      ∂((P none).conjugate.probability ⟨s, hsI⟩ : Measure _) ≤ β := by
  classical
  refine ENNReal.le_of_forall_pos_le_add fun e he _ => ?_
  have he' : (0 : ℝ) < e := he
  obtain ⟨ns, hns, hat⟩ := exists_atlas_point hS hS.ordConnected_times hIn
    hS.regularPartsCompatible' strictMono_id
  set ν : Measure ((P none).flow.Slice ⟨s, hsI⟩) :=
    ((P none).conjugate.probability ⟨s, hsI⟩ : Measure ((P none).flow.Slice ⟨s, hsI⟩))
    with hν
  set v := nonterminalDensity (hS.ordConnected_times none) (P none).conjugate with hv
  set f : (P none).flow.Slice ⟨s, hsI⟩ → ℝ := fun y => -Real.log (v ⟨⟨s, hsI⟩, y⟩) - cn
    with hf
  have hlater : ∃ r ∈ I none, s < r := by
    obtain ⟨r, hr, hsr⟩ := (mem_nonterminalTimes_iff.2 ⟨hsI, hsm none⟩).2
    exact ⟨r, (P none).subset hr, hsr⟩
  -- each point of `G` is a member point at the interior time `s`
  have hpt : ∀ y : G, ∃ K : ConvergenceChart (fun o => P (o.map (id ∘ ns)))
      (C.reindex (Option.map (id ∘ ns))) J,
      ∃ hsK : s ∈ interior K.lim.times, ∃ p : K.lim.Carrier,
        K.lim.slice ⟨_, interior_subset hsK⟩ p = y.1 := by
    rintro ⟨y, hy⟩
    obtain ⟨K, p, ⟨t, htm⟩, hpt, hti⟩ := hat _ (hGs y hy) hlater
    have hts : t = s := congrArg (fun z : (P none).flow.SpaceTime => (z.time : ℝ)) hpt
    subst hts
    exact ⟨K, hti, p, (K.lim.eq_slice_of_toSpaceTime_eq (t := ⟨_, htm⟩) hpt).2⟩
  choose K hsK p hp using hpt
  have hIl : ∀ t ∈ (P none).times, ∃ r ∈ (P none).times, r < t := by
    rw [(P none).subset.antisymm (hS.fullyDefined none)]
    exact hS.leftOpen none
  have hacc : IsLeftAccumulationTime (P none).times s :=
    isLeftAccumulationTime_of_leftOpen (hS.ordConnected_times none) hIl hsI
  have hemb : ∀ i : G, IsOpenEmbedding ((K i).lim.slice ⟨_, interior_subset (hsK i)⟩) :=
    fun i => (K i).lim.isOpenEmbedding_slice_of_leftAccumulation _ hacc
  set O : G → Set ((P none).flow.Slice ⟨s, hsI⟩) :=
    fun i => range ((K i).lim.slice ⟨_, interior_subset (hsK i)⟩) with hO
  have hOo : ∀ i, IsOpen (O i) := fun i => (hemb i).isOpen_range
  -- `ψ ∘ f` is continuous, hence bounded, on `G`
  have hfc : ContinuousOn f G := fun y hy => by
    have hsO : s ∈ (K ⟨y, hy⟩).lim.openTimes :=
      (K ⟨y, hy⟩).lim.mem_openTimes_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hsK ⟨y, hy⟩))
    obtain ⟨hc, hpos⟩ := continuousAt_pos_nonterminalDensity_slice hS (K ⟨y, hy⟩).lim hsO
      (hsm none) (p ⟨y, hy⟩)
    have hpy : (K ⟨y, hy⟩).lim.slice ⟨s, hsO.1⟩ (p ⟨y, hy⟩) = y := hp ⟨y, hy⟩
    rw [hpy] at hc hpos
    exact ((hc.log hpos.ne').neg.sub continuousAt_const).continuousWithinAt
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
  -- the piece estimate on each piece
  have hS' := hS.comp_strictMono (strictMono_id.comp hns)
  have hch := fun i (_ : i ∈ F) =>
    chartPieceConj_lintegral_le hVol hS' (K i) (hsK i) (fun o => hsm _) (Q i) (hQc i) ψ hψ cn
      ε' hε'0
  have hev1 := (eventually_all_finset F).2 hch
  have hev2 : ∀ᶠ k in atTop, ∀ i ∈ F, ∀ j ∈ F, i ≠ j →
      ∀ (ha : s ∈ ((K i).chart k).times) (hb : s ∈ ((K j).chart k).times),
        Disjoint ((fun q => ((K i).chart k).toSpaceTime ((K i).toCarrier k q, ⟨_, ha⟩)) '' Q i)
          ((fun q => ((K j).chart k).toSpaceTime ((K j).toCarrier k q, ⟨_, hb⟩)) '' Q j) := by
    refine (eventually_all_finset F).2 fun i hi => (eventually_all_finset F).2 fun j hj => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    refine (ConvergenceChart.eventually_disjoint_shiftedImages hS' (K i) (K j) (hsK i) (hsK j)
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => s) atTop (𝓝 s)) (hQc i) (hQc j) ?_).mono
        fun _ h _ => h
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
  rcases G.eq_empty_or_nonempty with hG0 | ⟨y₀, hy₀⟩
  · rw [hG0, Measure.restrict_empty, lintegral_zero_measure]
    exact bot_le
  have hev4 := (K ⟨y₀, hy₀⟩).eventually_mem_times (interior_subset (hsK ⟨y₀, hy₀⟩))
  obtain ⟨k, h1, h2, h3, hk'⟩ := (hev1.and (hev2.and (hev3.and hev4))).exists
  choose hkc hmeas hbd using fun i (hi : i ∈ F) => h1 i hi hk'
  set νk : Measure ((P (some (id (ns k)))).flow.Slice ⟨s, hk'⟩) :=
    ((P (some (id (ns k)))).conjugate.probability ⟨s, hk'⟩ :
      Measure ((P (some (id (ns k)))).flow.Slice ⟨s, hk'⟩)) with hνk
  set fk : (P (some (id (ns k)))).flow.Slice ⟨s, hk'⟩ → ℝ := fun y =>
    -Real.log (nonterminalDensity (hS.ordConnected_times (some (id (ns k))))
      (P (some (id (ns k)))).conjugate ⟨⟨s, hk'⟩, y⟩) - cn with hfk
  set E : G → Set ((P (some (id (ns k)))).flow.Slice ⟨s, hk'⟩) := fun i =>
    if h : s ∈ ((K i).chart k).times then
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
    exact congrArg (fun y => (⟨_, y⟩ : (P (some (id (ns k)))).flow.SpaceTime)) hab
  set G' := ⋃ i ∈ F, g i with hG'
  have hG'm : MeasurableSet G' := Finset.measurableSet_biUnion F fun i _ => hgm i
  set φ : (P none).flow.Slice ⟨s, hsI⟩ → ℝ≥0∞ := fun y => ENNReal.ofReal (ψ (f y)) with hφ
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

end RicciFlow.Bamler.Structure
