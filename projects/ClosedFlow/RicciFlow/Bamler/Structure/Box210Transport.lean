/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box210Good
import RicciFlow.Bamler.MetricFlow.ParabolicLimitIdentificationLocal

/-! # Tools for the transport of `Box210IntrinsicGoodStatement` through atlas members

Bamler III, arXiv:2009.03243v2, proof of `Thm_NN_in_limit` (a) (l.5293–5302), with Bamler II,
Theorem 9.21 (a), (c), (f) in atlas form.

* `exists_disjoint_compact_pieces`: a compact `G` covered by finitely many open sets `O_i`
  contains pairwise disjoint compact pieces `G_i ⊆ G ∩ O_i` exhausting `G` up to mass `η`, for a
  finite measure that is inner regular by compacts.
* `ConvergenceChart.eventually_disjoint_shiftedImages`: disjoint compact pieces of two limit
  charts at a time `s` have disjoint stage images at stage times `T k → s`, eventually. A
  collision subsequence has converging carrier coordinates in both charts, so by Theorem 9.21 (c)
  (`converges_iff`) the colliding stage points converge within `𝔉` to two points of the limit
  slices, which agree (`ConvergenceChart.eq_of_pointConvergesWithin`). This is the time-shifted
  form of `ConvergenceChart.eventually_disjoint_sliceImages_of_isCompact`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped ENNReal NNReal

namespace RicciFlow.Bamler.Structure

section Pieces

variable {X ι : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

/-- **Disjoint compact pieces of a compact set under a finite open cover.** For a finite measure
inner regular by compacts, a compact `G ⊆ ⋃_{i ∈ F} O_i` (with `F` finite, `O_i` open) contains
compact pieces `g i ⊆ G ∩ O_i`, pairwise disjoint on `F`, with `μ(G ∖ ⋃_{i ∈ F} g i) ≤ η`. -/
theorem exists_disjoint_compact_pieces (μ : Measure X) [IsFiniteMeasure μ]
    [μ.InnerRegularCompactLTTop] (O : ι → Set X) (hO : ∀ i, IsOpen (O i)) (F : Finset ι) :
    ∀ G : Set X, IsCompact G → G ⊆ ⋃ i ∈ F, O i → ∀ η : ℝ≥0∞, 0 < η →
      ∃ g : ι → Set X, (∀ i, IsCompact (g i)) ∧ (∀ i, g i ⊆ G ∩ O i) ∧
        (F : Set ι).PairwiseDisjoint g ∧ μ (G \ ⋃ i ∈ F, g i) ≤ η := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro G _ hG η _
    have hG0 : G = ∅ := subset_empty_iff.mp (by simpa using hG)
    refine ⟨fun _ => ∅, fun _ => isCompact_empty, fun _ => empty_subset _, ?_, ?_⟩
    · intro i _ j _ _
      exact disjoint_bot_left
    · simp [hG0]
  | insert a F ha ih =>
    intro G hG hGF η hη
    have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
    have hA : MeasurableSet (G ∩ O a) := hG.isClosed.measurableSet.inter (hO a).measurableSet
    obtain ⟨Fa, hFaA, hFac, hFaμ⟩ :=
      hA.exists_isCompact_sdiff_lt (μ := μ) (measure_ne_top μ _) hη2.ne'
    have hG₂ : IsCompact (G \ O a) := hG.diff (hO a)
    have hG₂F : G \ O a ⊆ ⋃ i ∈ F, O i := by
      intro x hx
      have := hGF hx.1
      simp only [Finset.mem_insert, mem_iUnion, exists_prop] at this
      obtain ⟨i, hi | hi, hxi⟩ := this
      · subst hi
        exact absurd hxi hx.2
      · exact mem_biUnion hi hxi
    obtain ⟨g', hg'c, hg'G, hg'd, hg'μ⟩ := ih (G \ O a) hG₂ hG₂F (η / 2) hη2
    refine ⟨Function.update g' a Fa, fun i => ?_, fun i => ?_, ?_, ?_⟩
    · by_cases hi : i = a
      · subst hi
        simpa using hFac
      · simpa [Function.update_of_ne hi] using hg'c i
    · by_cases hi : i = a
      · subst hi
        simpa using hFaA
      · rw [Function.update_of_ne hi]
        exact (hg'G i).trans (inter_subset_inter_left _ sdiff_subset)
    · intro i hi j hj hij
      simp only [Function.onFun]
      simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at hi hj
      have hga : Function.update g' a Fa a = Fa := by simp
      rcases hi with rfl | hi <;> rcases hj with rfl | hj
      · exact absurd rfl hij
      · have hja : j ≠ i := fun h => ha (h ▸ hj)
        rw [hga, Function.update_of_ne hja]
        exact disjoint_left.2 fun x hx hx' => ((hg'G j hx').1.2) (hFaA hx).2
      · have hia : i ≠ j := fun h => ha (h ▸ hi)
        rw [hga, Function.update_of_ne hia]
        exact disjoint_left.2 fun x hx' hx => ((hg'G i hx').1.2) (hFaA hx).2
      · have hia : i ≠ a := fun h => ha (h ▸ hi)
        have hja : j ≠ a := fun h => ha (h ▸ hj)
        rw [Function.update_of_ne hia, Function.update_of_ne hja]
        exact hg'd hi hj hij
    · have hsub : G \ ⋃ i ∈ insert a F, Function.update g' a Fa i ⊆
          ((G ∩ O a) \ Fa) ∪ ((G \ O a) \ ⋃ i ∈ F, g' i) := by
        intro x ⟨hxG, hx⟩
        simp only [Finset.mem_insert, mem_iUnion, exists_prop, not_exists, not_and] at hx
        by_cases hxa : x ∈ O a
        · left
          refine ⟨⟨hxG, hxa⟩, fun hxF => hx a (Or.inl rfl) ?_⟩
          simpa using hxF
        · right
          refine ⟨⟨hxG, hxa⟩, ?_⟩
          simp only [mem_iUnion, exists_prop, not_exists, not_and]
          intro i hi hxi
          have hia : i ≠ a := fun h => ha (h ▸ hi)
          exact hx i (Or.inr hi) (by rw [Function.update_of_ne hia]; exact hxi)
      calc μ (G \ ⋃ i ∈ insert a F, Function.update g' a Fa i)
          ≤ μ ((G ∩ O a) \ Fa) + μ ((G \ O a) \ ⋃ i ∈ F, g' i) :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ ≤ η / 2 + η / 2 := add_le_add hFaμ.le hg'μ
        _ = η := ENNReal.add_halves η

end Pieces

section Disjoint

universe u v
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}

/-- **Disjoint compact limit pieces have disjoint stage images at converging stage times.**
For two atlas members, a time `s` interior to both chart intervals, stage times `T k → s` and
compact carrier sets `Qα`, `Qβ` with disjoint limit slice images at `s`, eventually the stage
slice images at `T k` are disjoint. -/
theorem ConvergenceChart.eventually_disjoint_shiftedImages {H : ℝ≥0} (hS : Setting P C J H)
    (Kα Kβ : ConvergenceChart P C J) {s : ℝ} (hsα : s ∈ interior Kα.lim.times)
    (hsβ : s ∈ interior Kβ.lim.times) {T : ℕ → ℝ} (hT : Tendsto T atTop (𝓝 s))
    {Qα : Set Kα.lim.Carrier} {Qβ : Set Kβ.lim.Carrier}
    (hQα : IsCompact Qα) (hQβ : IsCompact Qβ)
    (hdisj : Disjoint
      ((fun p => Kα.lim.toSpaceTime (p, ⟨s, interior_subset hsα⟩)) '' Qα)
      ((fun q => Kβ.lim.toSpaceTime (q, ⟨s, interior_subset hsβ⟩)) '' Qβ)) :
    ∀ᶠ k in atTop, ∀ (ha : T k ∈ (Kα.chart k).times) (hb : T k ∈ (Kβ.chart k).times),
      Disjoint
        ((fun p => (Kα.chart k).toSpaceTime (Kα.toCarrier k p, ⟨T k, ha⟩)) '' Qα)
        ((fun q => (Kβ.chart k).toSpaceTime (Kβ.toCarrier k q, ⟨T k, hb⟩)) '' Qβ) := by
  classical
  by_contra h
  have hbad := not_eventually.mp h
  have hcoll : ∃ᶠ k in atTop,
      ∃ (ha : T k ∈ (Kα.chart k).times) (hb : T k ∈ (Kβ.chart k).times),
        ∃ p ∈ Qα, ∃ q ∈ Qβ,
          (Kα.chart k).toSpaceTime (Kα.toCarrier k p, ⟨T k, ha⟩) =
            (Kβ.chart k).toSpaceTime (Kβ.toCarrier k q, ⟨T k, hb⟩) := by
    apply hbad.mono
    intro k hk
    push Not at hk
    obtain ⟨ha, hb, hd⟩ := hk
    obtain ⟨z, ⟨p, hp, hpz⟩, ⟨q, hq, hqz⟩⟩ := Set.not_disjoint_iff.mp hd
    exact ⟨ha, hb, p, hp, q, hq, hpz.trans hqz.symm⟩
  obtain ⟨κ, hκ, hκcoll⟩ := extraction_of_frequently_atTop hcoll
  choose ha hb p hp q hq heq using hκcoll
  let : SecondCountableTopology Kα.lim.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin Kα.lim.dim)) Kα.lim.Carrier
  let : SecondCountableTopology Kβ.lim.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin Kβ.lim.dim)) Kβ.lim.Carrier
  obtain ⟨⟨pInf, qInf⟩, ⟨hpInf, hqInf⟩, μ, hμ, hconv⟩ :=
    (hQα.prod hQβ).tendsto_subseq (fun k => show (p k, q k) ∈ Qα ×ˢ Qβ from ⟨hp k, hq k⟩)
  let ν := κ ∘ μ
  have hν : StrictMono ν := hκ.comp hμ
  have hTν : Tendsto (fun k => T (ν k)) atTop (𝓝 s) := hT.comp hν.tendsto_atTop
  have hevα : ∀ᶠ k in atTop, T (ν k) ∈ Kα.lim.times :=
    hTν.eventually (mem_interior_iff_mem_nhds.1 hsα)
  have hevβ : ∀ᶠ k in atTop, T (ν k) ∈ Kβ.lim.times :=
    hTν.eventually (mem_interior_iff_mem_nhds.1 hsβ)
  let xs : ∀ k, (P (some (ν k))).flow.SpaceTime := fun k =>
    (Kα.chart (ν k)).toSpaceTime (Kα.toCarrier (ν k) (p (μ k)), ⟨T (ν k), ha (μ k)⟩)
  have hα := (Kα.converges_iff ν hν pInf ⟨s, interior_subset hsα⟩ xs).2
    ⟨fun k => (p (μ k), T (ν k)), hevα.mono (fun k hk => ⟨ha (μ k), hk, rfl⟩),
      ((continuous_fst.tendsto (pInf, qInf)).comp hconv).prodMk_nhds hTν⟩
  have hβ := (Kβ.converges_iff ν hν qInf ⟨s, interior_subset hsβ⟩ xs).2
    ⟨fun k => (q (μ k), T (ν k)), hevβ.mono (fun k hk => ⟨hb (μ k), hk, (heq (μ k)).symm⟩),
      ((continuous_snd.tendsto (pInf, qInf)).comp hconv).prodMk_nhds hTν⟩
  have hlim := ConvergenceChart.eq_of_pointConvergesWithin (hS.comp_strictMono hν)
    (Kα.comp hν) (Kβ.comp hν) (p := pInf) (q := qInf)
    (t := ⟨s, interior_subset hsα⟩) (t' := ⟨s, interior_subset hsβ⟩) hsα hsβ hα hβ
  exact Set.disjoint_left.mp hdisj ⟨pInf, hpInf, rfl⟩ ⟨qInf, hqInf, hlim.symm⟩

end Disjoint

end RicciFlow.Bamler.Structure
