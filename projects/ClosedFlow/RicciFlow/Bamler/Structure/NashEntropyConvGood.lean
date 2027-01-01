/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashEntropyConvPiece

/-! # Smooth convergence on compacts of `R*` and the intrinsic convergence, in general

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_NN_in_limit` (a) (l.5251),
proof l.5276–5302, with Bamler II, Theorem 9.21 (a), (c), (e), (f) in atlas form.

The proofs of `box210IntrinsicGood_of_chartPiece` and `box210IntrinsicConvergence_of_children`
use the Subsection 2.3 limit only through `Setting`; here they are ported to an arbitrary family.

* `exists_subseq_good_rows`: along a further subsequence of every subsequence, for every compact
  `G ⊆ R_s ∩ R*_s`, row sets `G_k` with `ν_k(G_kᶜ) ≤ ν(Gᶜ) + ε` and the integrals of `f`
  within `ε` (the chart piece `box210ChartPiece` is already generic).
* `tendsto_limitPointedNash_of_rowBounds`: **intrinsic convergence**
  `𝒩_{x_k}(τ) → 𝒩_{x_∞}(τ)` for the pairs `P k`, under the null condition, given
  `NashBaseBounds` at the rows with one constant `B ≥ 0` for large `k`. The bound at `x_∞`
  comes from `nashBaseBounds_of_rows`.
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

/-- **Smooth convergence on compacts of `R*`**, in the general setting (the proof of
`box210IntrinsicGood_of_chartPiece`, over the proved chart piece `box210ChartPiece`). -/
theorem exists_subseq_good_rows (hS : Setting P C W H) (hIn : ∀ o, (P o).times.Nontrivial)
    (n : ℕ) (X : ∀ o, (P o).flow.SpaceTime)
    (hconv : C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) W)
    (τ : ℝ) (hτ : 0 < τ) (hbase : ((X none).time : ℝ) - τ ∈ (P none).times)
    (hnull : (P none).flow.kernel ⟨_, hbase⟩ (X none).time (sub_le_self _ hτ.le) (X none).point
        {y | (⟨⟨_, hbase⟩, y⟩ : (P none).flow.SpaceTime) ∉
          smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) : ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ G : Set ((P none).flow.Slice ⟨_, hbase⟩), IsCompact G →
        G ⊆ regularSlice (P none).flow ⟨_, hbase⟩ →
        (∀ y ∈ G, (⟨⟨_, hbase⟩, y⟩ : (P none).flow.SpaceTime) ∈
          smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible') →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
          ∀ hk : 0 < τ ∧
            (((X (some (σ (ns k)))).time : ℝ) - τ ∈ (P (some (σ (ns k)))).times),
          ∃ Gk : Set ((P (some (σ (ns k)))).flow.Slice ⟨_, hk.2⟩),
            MeasurableSet Gk ∧
            nashBaseMeasure (P (some (σ (ns k)))).flow (X (some (σ (ns k)))) τ hk Gkᶜ ≤
              nashBaseMeasure (P none).flow (X none) τ ⟨hτ, hbase⟩ Gᶜ +
                ENNReal.ofReal ε ∧
            |(∫ y in Gk,
                nashIntegrand (P (some (σ (ns k)))).flow n (X (some (σ (ns k)))) τ hk y
                ∂nashBaseMeasure (P (some (σ (ns k)))).flow (X (some (σ (ns k)))) τ hk) -
              ∫ y in G, nashIntegrand (P none).flow n (X none) τ ⟨hτ, hbase⟩ y
                ∂nashBaseMeasure (P none).flow (X none) τ ⟨hτ, hbase⟩| ≤ ε := by
  classical
  have hc : Box210ChartPieceStatement.{u, u} := box210ChartPiece
  obtain ⟨ns, hns, hat⟩ := exists_atlas_point hS hS.ordConnected_times hIn
    hS.regularPartsCompatible' hσ
  refine ⟨ns, hns, fun G hGc hGR hGs ε hε => ?_⟩
  set ν := nashBaseMeasure (P none).flow (X none) τ ⟨hτ, hbase⟩ with hν
  set f := nashIntegrand (P none).flow n (X none) τ ⟨hτ, hbase⟩ with hf
  have := nashBaseMeasure_isFiniteMeasure (P none).flow (X none) τ ⟨hτ, hbase⟩
  have hIl := (hS.ordConnected_leftOpen_times none).2
  have hacc : IsLeftAccumulationTime (P none).times (((X none).time : ℝ) - τ) :=
    isLeftAccumulationTime_of_leftOpen (hS.ordConnected_times none) hIl hbase
  -- each point of `G` is a member point at the interior time `s`
  have hpt : ∀ y : G, ∃ K : ConvergenceChart
      (fun o => P (o.map (σ ∘ ns))) (C.reindex (Option.map (σ ∘ ns))) W,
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
  -- `f` is continuous on `G`
  have hfc : ContinuousOn f G := by
    intro y hy
    apply ContinuousAt.continuousWithinAt
    set i : G := ⟨y, hy⟩
    have hsO : ((X none).time : ℝ) - τ ∈ (K i).lim.openTimes :=
      (K i).lim.mem_openTimes_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hsK i))
    have hlt : ((X none).time : ℝ) - τ < ((X none).time : ℝ) := by linarith
    have hcont := (isChartDensityBefore_regularPartHeatKernel (hS.ordConnected_times none) hIl
      (X none) (K i).lim _ hsO hlt).1
    have hy' : (K i).lim.slice ⟨_, interior_subset (hsK i)⟩ (p i) ∈ G := by
      rw [hp i]
      exact hy
    have hreg := hGR hy'
    have hpos : 0 < (P none).flow.regularPartHeatKernel (X none)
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
    set κ := (P none).flow.kernel ⟨_, hbase⟩ (X none).time (sub_le_self _ hτ.le)
      (X none).point
      with hκ
    have hsub : (regularSlice (P none).flow ⟨_, hbase⟩)ᶜ ⊆
        {y | (⟨⟨_, hbase⟩, y⟩ : (P none).flow.SpaceTime) ∉
          smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'} := by
      intro y hy hys
      exact hy (lemma923_chart_uniform_bounded hS hS.ordConnected_times hIn
        hS.regularPartsCompatible' _ hys
        ⟨(X none).time, (P none).subset (X none).time.2, by simp; linarith⟩).1
    have h0 : κ (regularSlice (P none).flow ⟨_, hbase⟩)ᶜ = 0 := measure_mono_null hsub hnull
    have hle : κ univ ≤ κ (regularSlice (P none).flow ⟨_, hbase⟩) := by
      calc κ univ ≤ κ (regularSlice (P none).flow ⟨_, hbase⟩) +
            κ (regularSlice (P none).flow ⟨_, hbase⟩)ᶜ := by
            rw [← union_compl_self (regularSlice (P none).flow ⟨_, hbase⟩)]
            exact measure_union_le _ _
        _ = _ := by rw [h0, add_zero]
    have : IsProbabilityMeasure κ :=
      ((P none).flow.markov _ _ _).isProbabilityMeasure (X none).point
    rw [hν, nashBaseMeasure, Measure.restrict_apply_univ]
    change κ (regularSlice (P none).flow ⟨_, hbase⟩) = 1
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
  set xs : ∀ k, (P (some (σ (ns k)))).flow.SpaceTime := fun k => X (some (σ (ns k))) with hxs
  have hconv' : (C.reindex (Option.map (σ ∘ ns))).PointConvergesWithin
      (fun o => (extend (P := fun o => P (o.map (σ ∘ ns)))
        (X none) xs o).time)
      (fun o => (extend (P := fun o => P (o.map (σ ∘ ns)))
        (X none) xs o).point) W :=
    (pointConvergesWithin_congr (C := C.reindex (Option.map (σ ∘ ns)))
      (X := fun o => X (o.map (σ ∘ ns)))
      (Y := extend (P := fun o => P (o.map (σ ∘ ns)))
        (X none) xs)
      (by funext o; cases o <;> rfl) W).1 (hconv.comp_strictMono (hσ.comp hns))
  have hS' := hS.comp_strictMono (hσ.comp hns)
  have hch := fun i (_ : i ∈ F) =>
    hc hS' (K i) n _ xs hconv' τ hτ (hsK i) (Q i) (hQc i) ε' hε'0
  have hev1 := (eventually_all_finset F).2 hch
  have hTt : Tendsto (fun k => (((X (some k)).time : ℝ))) atTop (𝓝 ((X none).time : ℝ)) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  have hT : Tendsto (fun k => ((X (some (σ (ns k)))).time : ℝ) - τ) atTop
      (𝓝 (((X none).time : ℝ) - τ)) :=
    (hTt.comp (hσ.comp hns).tendsto_atTop).sub_const τ
  have hev2 : ∀ᶠ k in atTop, ∀ i ∈ F, ∀ j ∈ F, i ≠ j →
      ∀ (ha : ((X (some (σ (ns k)))).time : ℝ) - τ ∈ ((K i).chart k).times)
        (hb : ((X (some (σ (ns k)))).time : ℝ) - τ ∈ ((K j).chart k).times),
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
  set νk := nashBaseMeasure (P (some (σ (ns k)))).flow (X (some (σ (ns k)))) τ hk' with hνk
  have := nashBaseMeasure_isFiniteMeasure (P (some (σ (ns k)))).flow (X (some (σ (ns k)))) τ hk'
  set E : G → Set ((P (some (σ (ns k)))).flow.Slice ⟨_, hk'.2⟩) := fun i =>
    if h : ((X (some (σ (ns k)))).time : ℝ) - τ ∈ ((K i).chart k).times then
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
      (P (some (σ (ns k)))).flow.SpaceTime)) hab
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
    have hsk : (∫ y in Gk, nashIntegrand (P (some (σ (ns k)))).flow n
        (X (some (σ (ns k)))) τ hk' y ∂νk) =
        ∑ i ∈ F, ∫ y in E i, nashIntegrand (P (some (σ (ns k)))).flow n
          (X (some (σ (ns k)))) τ hk' y ∂νk :=
      integral_biUnion_finset F hEm hEd fun i hi => by
        rw [hE i hi]
        exact hint i hi
    have hs : (∫ y in G', f y ∂ν) = ∑ i ∈ F, ∫ y in g i, f y ∂ν :=
      integral_biUnion_finset F (fun i _ => hgm i) hgd fun i _ => hfi i
    have hGs' :
        (∫ y in G, f y ∂ν) = (∫ y in G', f y ∂ν) + ∫ y in G \ G', f y ∂ν := by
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
    have hsum : |(∑ i ∈ F, ∫ y in E i, nashIntegrand (P (some (σ (ns k)))).flow n
          (X (some (σ (ns k)))) τ hk' y ∂νk) -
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
    calc _ = |((∑ i ∈ F, ∫ y in E i, nashIntegrand (P (some (σ (ns k)))).flow n
            (X (some (σ (ns k)))) τ hk' y ∂νk) -
          ∑ i ∈ F, ∫ y in g i, f y ∂ν) - ∫ y in G \ G', f y ∂ν| := by
          rw [hs]
          congr 1
          ring
      _ ≤ _ := abs_sub _ _
      _ ≤ m * ε' + M' * η := add_le_add hsum hrest
      _ ≤ ε := by linarith

/-- **Intrinsic convergence of the pointed Nash entropies**, in the general setting (the proof
of `box210IntrinsicConvergence_of_children`; Bamler III, l.5276–5302). Under the null condition
`ν_{x_∞; t_∞ - τ}(𝒮*) = 0`, if for large `k` the rows satisfy `NashBaseBounds` with one `B ≥ 0`,
then `𝒩_{x_k}(τ) → 𝒩_{x_∞}(τ)` for the intrinsic entropies of the pairs. -/
theorem tendsto_limitPointedNash_of_rowBounds (hS : Setting P C W H)
    (hIn : ∀ o, (P o).times.Nontrivial) (n : ℕ) (X : ∀ o, (P o).flow.SpaceTime)
    (hconv : C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) W)
    (τ : ℝ) (hτ : 0 < τ) (hbase : ((X none).time : ℝ) - τ ∈ (P none).times)
    (hnull : (P none).flow.kernel ⟨_, hbase⟩ (X none).time (sub_le_self _ hτ.le) (X none).point
        {y | (⟨⟨_, hbase⟩, y⟩ : (P none).flow.SpaceTime) ∉
          smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0)
    (B : ℝ) (hB0 : 0 ≤ B)
    (hrow : ∀ᶠ k in atTop,
      ∀ hk : 0 < τ ∧ (((X (some k)).time : ℝ) - τ ∈ (P (some k)).times),
        NashBaseBounds (P (some k)).flow n (X (some k)) τ hk B) :
    Tendsto (fun k => limitPointedNash (P (some k)).flow n (X (some k)) τ) atTop
      (𝓝 (limitPointedNash (P none).flow n (X none) τ)) := by
  obtain ⟨hl1, hl2, hl3⟩ := nashBaseBounds_of_rows hS hIn n X hconv τ hτ hbase hnull B hB0 hrow
  have hTt : Tendsto (fun k => (((X (some k)).time : ℝ))) atTop (𝓝 ((X none).time : ℝ)) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  have hev := eventually_sub_sq_mem_times hS X hbase hTt hτ.le
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, -, hnsφ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨ms, hms, hG⟩ := exists_subseq_good_rows hS hIn n X hconv τ hτ hbase hnull (ns ∘ φ) hnsφ
  refine ⟨φ ∘ ms, ?_⟩
  have hsub : Tendsto (fun k => (ns ∘ φ) (ms k)) atTop atTop :=
    hnsφ.tendsto_atTop.comp hms.tendsto_atTop
  refine tendsto_of_forall_approx hB0 fun η hη ε hε => ?_
  obtain ⟨G, hGc, hGR, hGs, hGm⟩ :=
    exists_compact_smooth_of_null hS hIn (X none) τ hτ hbase hnull ε hε
  filter_upwards [hsub.eventually hrow, hsub.eventually hev, hG G hGc hGR hGs ε hε]
    with k hkb hke hkg
  have hk : 0 < τ ∧ (((X (some ((ns ∘ φ) (ms k)))).time : ℝ) - τ ∈
      (P (some ((ns ∘ φ) (ms k)))).times) := ⟨hτ, hke.1⟩
  obtain ⟨Gk, hGkm, hGkμ, hGkI⟩ := hkg hk
  obtain ⟨hr1, hr2, hr3⟩ := hkb hk
  change |limitPointedNash (P (some ((ns ∘ φ) (ms k)))).flow n (X (some ((ns ∘ φ) (ms k)))) τ -
    limitPointedNash (P none).flow n (X none) τ| ≤ _
  rw [limitPointedNash_eq_nashBase _ _ _ _ hk,
    limitPointedNash_eq_nashBase _ _ _ _ ⟨hτ, hbase⟩]
  have := nashBaseMeasure_isFiniteMeasure (P none).flow (X none) τ ⟨hτ, hbase⟩
  have := nashBaseMeasure_isFiniteMeasure (P (some ((ns ∘ φ) (ms k)))).flow
    (X (some ((ns ∘ φ) (ms k)))) τ hk
  have e1 := abs_integral_sub_setIntegral_le_of_exp_half hB0 hη hr1 hr2 hr3 hGkm
  have e2 := abs_integral_sub_setIntegral_le_of_exp_half hB0 hη hl1 hl2 hl3
    hGc.isClosed.measurableSet
  have m1 : (nashBaseMeasure (P none).flow (X none) τ ⟨hτ, hbase⟩).real Gᶜ ≤ ε :=
    ENNReal.toReal_le_of_le_ofReal hε.le hGm
  have m2 : (nashBaseMeasure (P (some ((ns ∘ φ) (ms k)))).flow
      (X (some ((ns ∘ φ) (ms k)))) τ hk).real Gkᶜ ≤ 2 * ε := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hGkμ.trans ?_)
    rw [two_mul, ENNReal.ofReal_add hε.le hε.le]
    gcongr
  have hBη : 0 ≤ B + η⁻¹ := by positivity
  have p1 := mul_le_mul_of_nonneg_left m1 hBη
  have p2 := mul_le_mul_of_nonneg_left m2 hBη
  rw [abs_le] at e1 e2 hGkI ⊢
  constructor <;> nlinarith [e1.1, e1.2, e2.1, e2.2, hGkI.1, hGkI.2]

end RicciFlow.Bamler.Structure
