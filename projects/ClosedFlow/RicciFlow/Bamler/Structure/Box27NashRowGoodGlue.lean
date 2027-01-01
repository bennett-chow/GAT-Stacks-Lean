/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box27NashRowGoodPiece
import RicciFlow.Bamler.Structure.Box210Transport

/-! # The good sets for the distinguished conjugate heat flows of a `Setting`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (a),
l.5293–5302, with `μ_i` in place of `ν_{x'_i}` (`Thm_more_general_F_limit`, l.670–671), through
Bamler II, Theorem 9.21 in atlas form.

`conjGood_of_setting`: in a `Setting`, at a time `s` of the limit that is non-terminal in every
flow, along a further subsequence `σ ∘ ns` of every subsequence `σ`: for every compact `G` of the
limit slice inside `R*`, and `ε > 0`, for large `k` there is a measurable `G_k` in the stage slice
with `μ_{k,s}(G_kᶜ) ≤ μ_{∞,s}(Gᶜ) + ε` and
`|∫_{G_k} (-log v_k - c) dμ_{k,s} - ∫_G (-log v_∞ - c) dμ_{∞,s}| ≤ ε`, `v_o = nonterminalDensity`.

Proof. The glue of `box210IntrinsicGood_of_chartPiece` over `chartPieceConj_good`: the atlas
(`exists_atlas_point`, `ns` chosen before `G`) puts each point of `G` in an open chart slice image;
`-log v_∞ - c` is continuous on `G`, hence bounded; disjoint compact pieces
(`exists_disjoint_compact_pieces`) and the eventual disjointness of the stage images
(`ConvergenceChart.eventually_disjoint_shiftedImages`) give `G_k` as the union of the stage images.
Both measures are probability measures.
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

/-- **The good sets for the distinguished conjugate heat flows.** See the module docstring. -/
theorem conjGood_of_setting {H : ℝ≥0} (hS : Setting P C J H)
    (hIn : ∀ o, (P o).times.Nontrivial) {s : ℝ} (hsI : s ∈ (P none).times)
    (hsm : ∀ o, ¬ IsGreatest (P o).times s) (cn : ℝ) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ G : Set ((P none).flow.Slice ⟨s, hsI⟩), IsCompact G →
        (∀ y ∈ G, (⟨⟨s, hsI⟩, y⟩ : (P none).flow.SpaceTime) ∈
          smoothSet C J hS.ordConnected_times hIn hS.regularPartsCompatible') →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ hk : s ∈ (P (some (σ (ns k)))).times,
          ∃ Gk : Set ((P (some (σ (ns k)))).flow.Slice ⟨s, hk⟩), MeasurableSet Gk ∧
            ((P (some (σ (ns k)))).conjugate.probability ⟨s, hk⟩ : Measure _) Gkᶜ ≤
              ((P none).conjugate.probability ⟨s, hsI⟩ : Measure _) Gᶜ + ENNReal.ofReal ε ∧
            |(∫ y in Gk, -Real.log (nonterminalDensity (hS.ordConnected_times (some (σ (ns k))))
                  (P (some (σ (ns k)))).conjugate ⟨⟨s, hk⟩, y⟩) - cn
                ∂((P (some (σ (ns k)))).conjugate.probability ⟨s, hk⟩ : Measure _)) -
              ∫ y in G, -Real.log (nonterminalDensity (hS.ordConnected_times none)
                  (P none).conjugate ⟨⟨s, hsI⟩, y⟩) - cn
                ∂((P none).conjugate.probability ⟨s, hsI⟩ : Measure _)| ≤ ε := by
  classical
  obtain ⟨ns, hns, hat⟩ := exists_atlas_point hS hS.ordConnected_times hIn
    hS.regularPartsCompatible' hσ
  refine ⟨ns, hns, fun G hGc hGs ε hε => ?_⟩
  set ν : Measure ((P none).flow.Slice ⟨s, hsI⟩) :=
    ((P none).conjugate.probability ⟨s, hsI⟩ : Measure ((P none).flow.Slice ⟨s, hsI⟩))
    with hν
  set v := nonterminalDensity (hS.ordConnected_times none) (P none).conjugate with hv
  set f : (P none).flow.Slice ⟨s, hsI⟩ → ℝ := fun y => -Real.log (v ⟨⟨s, hsI⟩, y⟩) - cn
    with hf
  have hlater : ∃ r ∈ I none, s < r := by
    obtain ⟨r, hr, hsr⟩ := (mem_nonterminalTimes_iff.2 ⟨hsI, hsm none⟩).2
    exact ⟨r, (P none).subset hr, hsr⟩
  have hlater' : ∃ r ∈ (P none).times, s < r := (mem_nonterminalTimes_iff.2 ⟨hsI, hsm none⟩).2
  -- each point of `G` is a member point at the interior time `s`
  have hpt : ∀ y : G, ∃ K : ConvergenceChart (fun o => P (o.map (σ ∘ ns)))
      (C.reindex (Option.map (σ ∘ ns))) J,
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
  -- `f` is continuous, hence bounded, on `G`
  have hfc : ContinuousOn f G := fun y hy => by
    set i : G := ⟨y, hy⟩
    have hsO : s ∈ (K i).lim.openTimes :=
      (K i).lim.mem_openTimes_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hsK i))
    have hc := continuous_nonterminalDensity (hS.ordConnected_times none) (P none).conjugate
      (K i).lim hsO (hsm none)
    have hpos : 0 < v ((K i).lim.toSpaceTime (p i, ⟨s, hsO.1⟩)) :=
      nonterminalDensity_pos_of_mem_regularPart (P none) (hS.ordConnected_times none)
        ⟨(K i).lim, hsO.2, (p i, ⟨s, hsO.1⟩), rfl⟩ (hIl s hsI) hlater'
    have hcf : ContinuousAt (f ∘ (K i).lim.slice ⟨_, interior_subset (hsK i)⟩) (p i) :=
      ((hc.continuousAt.log hpos.ne').neg.sub continuousAt_const)
    have := ((hemb i).continuousAt_iff).1 hcf
    rw [hp i] at this
    exact this.continuousWithinAt
  obtain ⟨M, hM⟩ := hGc.exists_bound_of_continuousOn hfc
  set M' := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hfM : ∀ y ∈ G, |f y| ≤ M' := fun y hy => by
    rw [← Real.norm_eq_abs]
    exact (hM y hy).trans (le_max_left _ _)
  have hGm : MeasurableSet G := hGc.isClosed.measurableSet
  have hνr : ν.real G + ν.real Gᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hGm, measureReal_def, measure_univ,
      ENNReal.toReal_one]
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
  -- the piece estimate on each piece
  have hS' := hS.comp_strictMono (hσ.comp hns)
  have hch := fun i (_ : i ∈ F) =>
    chartPieceConj_good hS' (K i) (hsK i) (fun o => hsm _) (Q i) (hQc i) cn ε' hε'0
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
  filter_upwards [hev1, hev2] with k h1 h2 hk'
  choose hkc hmeas hmass hint hbd using fun i (hi : i ∈ F) => h1 i hi hk'
  set νk : Measure ((P (some (σ (ns k)))).flow.Slice ⟨s, hk'⟩) :=
    ((P (some (σ (ns k)))).conjugate.probability ⟨s, hk'⟩ :
      Measure ((P (some (σ (ns k)))).flow.Slice ⟨s, hk'⟩)) with hνk
  set fk : (P (some (σ (ns k)))).flow.Slice ⟨s, hk'⟩ → ℝ := fun y =>
    -Real.log (nonterminalDensity (hS.ordConnected_times (some (σ (ns k))))
      (P (some (σ (ns k)))).conjugate ⟨⟨s, hk'⟩, y⟩) - cn with hfk
  set E : G → Set ((P (some (σ (ns k)))).flow.Slice ⟨s, hk'⟩) := fun i =>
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
    exact congrArg (fun y => (⟨_, y⟩ : (P (some (σ (ns k)))).flow.SpaceTime)) hab
  set Gk := ⋃ i ∈ F, E i with hGk
  have hGkm : MeasurableSet Gk := Finset.measurableSet_biUnion F hEm
  set G' := ⋃ i ∈ F, g i with hG'
  have hG'G : G' ⊆ G := iUnion₂_subset fun i _ => (hgG i).trans inter_subset_left
  have hG'm : MeasurableSet G' := Finset.measurableSet_biUnion F fun i _ => hgm i
  refine ⟨Gk, hGkm, ?_, ?_⟩
  · have hlow : ENNReal.ofReal (1 - ε') * ν G' ≤ νk Gk := by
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
      rw [measureReal_add_measureReal_compl hGkm, measureReal_def, measure_univ,
        ENNReal.toReal_one]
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
    have hsk : (∫ y in Gk, fk y ∂νk) = ∑ i ∈ F, ∫ y in E i, fk y ∂νk :=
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
    have hsum : |(∑ i ∈ F, ∫ y in E i, fk y ∂νk) - ∑ i ∈ F, ∫ y in g i, f y ∂ν| ≤ m * ε' := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _i ∈ F, ε' := Finset.sum_le_sum fun i hi => by
            have h := hbd i hi
            rw [hQim i] at h
            rw [hE i hi]
            exact h
        _ = m * ε' := by rw [Finset.sum_const, nsmul_eq_mul]
    change |(∫ y in Gk, fk y ∂νk) - ∫ y in G, f y ∂ν| ≤ ε
    rw [hsk, hGs']
    calc _ = |((∑ i ∈ F, ∫ y in E i, fk y ∂νk) - ∑ i ∈ F, ∫ y in g i, f y ∂ν) -
          ∫ y in G \ G', f y ∂ν| := by
          rw [hs]
          congr 1
          ring
      _ ≤ _ := abs_sub _ _
      _ ≤ m * ε' + M' * η := add_le_add hsum hrest
      _ ≤ ε := by linarith

end RicciFlow.Bamler.Structure
