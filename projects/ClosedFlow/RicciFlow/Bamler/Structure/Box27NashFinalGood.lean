/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box27NashFinalGoodPiece
import RicciFlow.Bamler.Structure.Box210TransportGood
import RicciFlow.Bamler.Structure.Box27NashFatou
import RicciFlow.Bamler.Structure.Box27NashChildren
import RicciFlow.Bamler.MetricFlow.ParabolicLimitConjugateIdentify

/-! # `Box27NashFinalGoodStatement`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_more_general_F_limit`
(l.669–670), by the proof of `Thm_NN_in_limit` (a) (l.5293–5302) with `x'_∞ = x_∞` and
`ν_{x_∞;t} = μ_{∞,t}` (l.646–648); Bamler II, Theorem 9.21 (a), (f) in atlas form.

`box27NashFinalGood` proves `Box27NashFinalGoodStatement`.

Proof. The glue of `box210IntrinsicGood_of_chartPiece` at the time `s = -τ`, with the limit
kernel `ν_{x'_∞}` replaced by `μ_{∞,-τ}` and the chart piece `chartPieceFinal`. Its convergence
hypothesis `K_k(x'_k; ψ_k(·)) → v_∞` in `C^∞_loc` below the time `0` is Theorem 9.21 (f)
(`ConvergenceChart.conjugateTendsto_of_timeSets`) for the conjugate heat flows `L.finalFlows`
(the backward kernels of the row points, and `μ_∞`), which converge within `L.C` by
`L.ConvergesToFinal`, along the subsequence of the atlas (`comp_strictMono`), with terminal
times `t'_k → 0`; the chart densities are `regularPartHeatKernel` on the rows
(`isChartDensityBefore_regularPartHeatKernel`) and `v_∞ = nonterminalDensity` on the limit, where
`(-T_∞, 0)` has no greatest element. On the limit side `μ_{∞,-τ}(R_{-τ}ᶜ) = 0` (`final_null`),
so `finalBaseMeasure = μ_{∞,-τ}`, and on `G ⊆ R_{-τ}` the integrand `finalIntegrand` is
`-log v_∞ - c` a.e. (`ae_finalIntegrand_eq_nonterminalDensity`). The proof does not use
`Thm214Nash` or any consequence of it.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Bamler.Entropy
open scoped ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-- **`Box27NashFinalGoodStatement`.** See the module docstring. -/
theorem box27NashFinalGood : Box27NashFinalGoodStatement := by
  classical
  intro n _ Y₀ τ₀ Tinf L hS hIn hnull t' x' hc τ h σ hσ
  obtain ⟨ns, hns, hat⟩ := exists_atlas_point hS hS.ordConnected_times hIn
    hS.regularPartsCompatible' hσ
  refine ⟨ns, hns, fun G hGc hGR hGs ε hε => ?_⟩
  set cn : ℝ := (n : ℝ) / 2 * Real.log (4 * Real.pi * τ) with hcn
  set ν := (L.limit.conjugate.probability ⟨-τ, h.2.1⟩ : Measure (L.flow.Slice ⟨-τ, h.2.1⟩))
    with hν
  have hGm : MeasurableSet G := hGc.isClosed.measurableSet
  -- the limit side: `finalBaseMeasure = μ_{∞,-τ}` and the integrand on `G`
  have hRc : ν (regularSlice L.flow ⟨-τ, h.2.1⟩)ᶜ = 0 := by
    have hsub : (regularSlice L.flow ⟨-τ, h.2.1⟩)ᶜ ⊆
        {y | (⟨⟨-τ, h.2.1⟩, y⟩ : L.flow.SpaceTime) ∉
          smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible'} :=
      fun y hy hys => hy (lemma923_chart_uniform_bounded hS hS.ordConnected_times hIn
        hS.regularPartsCompatible' _ hys
        ⟨-(τ / 2), L.limit.subset h.2.2, by simp; linarith [h.1]⟩).1
    exact measure_mono_null hsub (L.final_null hS hIn hnull τ h)
  have hbase : L.finalBaseMeasure τ h = ν :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hRc)
  set f : L.flow.Slice ⟨-τ, h.2.1⟩ → ℝ := fun z => -Real.log (nonterminalDensity
    (hS.ordConnected_times none) (pairFamily L.toSmoothSeq Tinf L.limit none).conjugate
      ⟨⟨-τ, h.2.1⟩, z⟩) - cn with hf
  have hlim : (∫ z in G, L.finalIntegrand τ h z ∂L.finalBaseMeasure τ h) = ∫ z in G, f z ∂ν := by
    rw [hbase]
    exact setIntegral_congr_ae hGm (L.ae_finalIntegrand_eq_nonterminalDensity τ h G hGc hGR)
  rw [hlim, hbase]
  have : IsFiniteMeasure ν := by rw [hν]; infer_instance
  have hIl : ∀ t ∈ L.limit.times, ∃ r ∈ L.limit.times, r < t := by
    intro t ht
    rw [L.times_eq] at ht ⊢
    exact hS.leftOpen none t ht
  have hacc : IsLeftAccumulationTime L.limit.times (-τ) :=
    isLeftAccumulationTime_of_leftOpen (hS.ordConnected_times none) hIl h.2.1
  have hsm : ¬ IsGreatest (pairFamily L.toSmoothSeq Tinf L.limit none).times (-τ) :=
    fun hg => absurd (hg.2 h.2.2) (by linarith [h.1])
  have hlater : ∃ r ∈ (pairFamily L.toSmoothSeq Tinf L.limit none).times, -τ < r :=
    ⟨-(τ / 2), h.2.2, by linarith [h.1]⟩
  -- each point of `G` is a member point at the interior time `-τ`
  have hpt : ∀ y : G, ∃ K : ConvergenceChart
      (fun o => pairFamily L.toSmoothSeq Tinf L.limit (o.map (σ ∘ ns)))
      (L.C.reindex (Option.map (σ ∘ ns))) ∅,
      ∃ hsK : -τ ∈ interior K.lim.times, ∃ p : K.lim.Carrier,
        K.lim.slice ⟨_, interior_subset hsK⟩ p = y.1 := by
    rintro ⟨y, hy⟩
    obtain ⟨K, p, ⟨t, htm⟩, hpt, hti⟩ := hat _ (hGs y hy)
      ⟨-(τ / 2), L.limit.subset h.2.2, by change -τ < -(τ / 2); linarith [h.1]⟩
    have hts : t = -τ :=
      congrArg (fun z : L.flow.SpaceTime => (z.time : ℝ)) hpt
    subst hts
    exact ⟨K, hti, p, (K.lim.eq_slice_of_toSpaceTime_eq (t := ⟨_, htm⟩) hpt).2⟩
  choose K hsK p hp using hpt
  have hemb : ∀ i : G, IsOpenEmbedding ((K i).lim.slice ⟨_, interior_subset (hsK i)⟩) :=
    fun i => (K i).lim.isOpenEmbedding_slice_of_leftAccumulation _ hacc
  set O : G → Set (L.flow.Slice ⟨-τ, h.2.1⟩) :=
    fun i => range ((K i).lim.slice ⟨_, interior_subset (hsK i)⟩) with hO
  have hOo : ∀ i, IsOpen (O i) := fun i => (hemb i).isOpen_range
  -- `f` is continuous on `G`
  have hfc : ContinuousOn f G := by
    intro y hy
    apply ContinuousAt.continuousWithinAt
    set i : G := ⟨y, hy⟩
    have hsO : -τ ∈ (K i).lim.openTimes :=
      (K i).lim.mem_openTimes_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hsK i))
    obtain ⟨hcont, hpos⟩ := continuousAt_pos_nonterminalDensity_slice hS (K i).lim hsO hsm (p i)
    have hy' : (K i).lim.slice ⟨-τ, hsO.1⟩ (p i) = y := hp i
    rw [hy'] at hcont hpos
    exact (hcont.log hpos.ne').neg.sub continuousAt_const
  obtain ⟨M, hM⟩ := hGc.exists_bound_of_continuousOn hfc
  set M' := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hfM : ∀ y ∈ G, |f y| ≤ M' := fun y hy => by
    rw [← Real.norm_eq_abs]
    exact (hM y hy).trans (le_max_left _ _)
  have hνuniv : ν univ = 1 := by rw [hν]; exact measure_univ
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
  -- the stage points, and Theorem 9.21 (f) for the final flows on every atlas member
  have hκ : StrictMono (σ ∘ ns) := hσ.comp hns
  set xs : ∀ k, (pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).flow.SpaceTime :=
    fun k => ⟨t' (σ (ns k)), x' (σ (ns k))⟩ with hxs
  have hS' := hS.comp_strictMono hκ
  have hIl' : ∀ o : Option ℕ, ∀ t ∈ (pairFamily L.toSmoothSeq Tinf L.limit (o.map (σ ∘ ns))).times,
      ∃ r ∈ (pairFamily L.toSmoothSeq Tinf L.limit (o.map (σ ∘ ns))).times, r < t := fun o => by
    rw [(pairFamily L.toSmoothSeq Tinf L.limit (o.map (σ ∘ ns))).subset.antisymm
      (hS'.fullyDefined o)]
    exact hS'.leftOpen o
  have hnoG : ∀ r, ¬ IsGreatest (pairFamily L.toSmoothSeq Tinf L.limit none).times r := by
    intro r hg
    have hr : r ∈ limitTimes Tinf := L.limit.subset hg.1
    obtain ⟨hmem, hlt⟩ := half_mem_limitTimes hr
    rw [← L.times_eq] at hmem
    exact absurd (hg.2 hmem) (not_le.2 hlt)
  have hT0 : Tendsto (fun k => (t' (σ (ns k)) : ℝ)) atTop (𝓝 0) :=
    hc.1.comp hκ.tendsto_atTop
  have hconvK : ∀ K' : ConvergenceChart
      (fun o => pairFamily L.toSmoothSeq Tinf L.limit (o.map (σ ∘ ns)))
      (L.C.reindex (Option.map (σ ∘ ns))) ∅,
      CInfLocConvergesOn (n := K'.lim.dim) {z | z.1 ∈ interior K'.lim.times ∧ z.1 < 0}
        (fun k => pullFun (K'.chart k) (K'.toCarrier k)
          ((pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).flow.regularPartHeatKernel
            (xs k)))
        (pullFun K'.lim id (nonterminalDensity (hS'.ordConnected_times none)
          (pairFamily L.toSmoothSeq Tinf L.limit none).conjugate)) := by
    intro K'
    refine ConvergenceChart.conjugateTendsto_of_timeSets K'
      (fun o => o.elim 0 fun k => (t' (σ (ns k)) : ℝ)) hT0
      (fun o => L.finalTimes t' (o.map (σ ∘ ns))) (fun o => L.finalTimes_subset t' (o.map (σ ∘ ns)))
      ?_ (fun o => L.finalFlows t' x' (o.map (σ ∘ ns)))
      (fun o => match o with
        | none => nonterminalDensity (hS'.ordConnected_times none)
            (pairFamily L.toSmoothSeq Tinf L.limit none).conjugate
        | some k =>
            (pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).flow.regularPartHeatKernel
              (xs k)) ∅ (hc.2.comp_strictMono hκ) ?_
    · rintro (_ | k)
      · exact (inter_eq_left.2 fun t ht => (L.limit.subset ht).1).symm
      · rfl
    · rintro (_ | k) φ s hs hsS
      · exact ⟨continuous_nonterminalDensity (hS'.ordConnected_times none)
            (pairFamily L.toSmoothSeq Tinf L.limit none).conjugate φ hs (hnoG s),
          comap_eq_withDensity_nonterminalDensity (hS'.ordConnected_times none)
            (pairFamily L.toSmoothSeq Tinf L.limit none).conjugate φ hs (hnoG s)⟩
      · exact isChartDensityBefore_regularPartHeatKernel (hS'.ordConnected_times (some k))
          (hIl' (some k)) (xs k) φ s hs hsS.2
  have hT : Tendsto (fun k => (t' (σ (ns k)) : ℝ) - τ) atTop (𝓝 (-τ)) := by
    have := hT0.sub_const τ
    rwa [zero_sub] at this
  have hch := fun i (_ : i ∈ F) =>
    chartPieceFinal hS' (K i) n xs τ h.1 (by linarith [h.1] : -τ < 0) hT (hconvK (K i)) (hsK i)
      hlater (Q i) (hQc i) ε' hε'0
  have hev1 := (eventually_all_finset F).2 hch
  have hev2 : ∀ᶠ k in atTop, ∀ i ∈ F, ∀ j ∈ F, i ≠ j →
      ∀ (ha : (t' (σ (ns k)) : ℝ) - τ ∈ ((K i).chart k).times)
        (hb : (t' (σ (ns k)) : ℝ) - τ ∈ ((K j).chart k).times),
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
    ⟨t' (σ (ns k)), x' (σ (ns k))⟩ τ hk' with hνk
  have := nashBaseMeasure_isFiniteMeasure
    (pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).flow
    ⟨t' (σ (ns k)), x' (σ (ns k))⟩ τ hk'
  set E : G → Set ((pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).flow.Slice
      ⟨_, hk'.2⟩) := fun i =>
    if h : (t' (σ (ns k)) : ℝ) - τ ∈ ((K i).chart k).times then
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
        ⟨t' (σ (ns k)), x' (σ (ns k))⟩ τ hk' y ∂νk) =
        ∑ i ∈ F, ∫ y in E i, nashIntegrand
          (pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).flow n
          ⟨t' (σ (ns k)), x' (σ (ns k))⟩ τ hk' y ∂νk :=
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
          ⟨t' (σ (ns k)), x' (σ (ns k))⟩ τ hk' y ∂νk) -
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
            ⟨t' (σ (ns k)), x' (σ (ns k))⟩ τ hk' y ∂νk) -
          ∑ i ∈ F, ∫ y in g i, f y ∂ν) - ∫ y in G \ G', f y ∂ν| := by
          rw [hs]
          congr 1
          ring
      _ ≤ _ := abs_sub _ _
      _ ≤ m * ε' + M' * η := add_le_add hsum hrest
      _ ≤ ε := by linarith

end RicciFlow.Bamler.Structure
