/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientFixedSubsequenceCharts
import RicciFlow.Bamler.Structure.PStarSliceVolumeDisjointness

/-! # Finite compact mass tests on the prescribed ancient rows

The charts may have different offsets. All image sets are evaluated on the
same closed manifold with its original distinguished kernel at the same time.
-/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- A compact set, including one with positive boundary mass, may be tested
on any further sequence of the prescribed spatial maps. Its images are
compact on the same tail. -/
theorem original_strict_past_mass_on_given_rows (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ θ : ℕ → ℕ) (hσ : StrictMono σ) (hθ : StrictMono θ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (t : ℝ) (ht : t ∈ interior K.lim.times) (C : Set K.lim.Carrier) (hC : IsCompact C)
    (e : ℕ → K.lim.Carrier → N)
    (he : ∀ᶠ i in atTop, ∃ hi : t ∈ (K.chart (θ i)).times, ∀ z,
      e i z = ((K.chart (θ i)).slice ⟨t, hi⟩ (K.toCarrier (θ i) z)).val) :
    let R := P.originalOpenPairs none
    let τ : R.times := ⟨t, K.lim.times_subset (interior_subset ht)⟩
    (∀ᶠ i in atTop, IsCompact (e i '' C)) ∧
      Tendsto (fun i => (P.sliceKernel t (σ (θ i))).real (e i '' C)) atTop
        (𝓝 ((R.conjugate.probability τ : Measure (R.flow.Slice τ)).real
          (K.lim.slice ⟨t, interior_subset ht⟩ '' C))) := by
  classical
  intro R τ
  rcases C.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  obtain ⟨j, comp⟩ := P.original_strict_past_comparisons_on_fixed_subsequence full hH σ hσ
    (fun _ : Unit => K)
  obtain ⟨c, hW, hrow, hmap⟩ := comp θ hθ () t ht ⊤ ⟨x, Set.mem_univ _⟩
  let incl (z : K.lim.Carrier) : c.domain := ⟨z, by rw [hW]; exact Set.mem_univ _⟩
  have hincl : Continuous incl := continuous_id.subtype_mk _
  have hc := hC.image hincl
  have mass := c.compactMass (incl '' C) hc
  have proj : Subtype.val '' (incl '' C) = C := by
    rw [image_image]
    exact image_id _
  have align : ∀ᶠ i in atTop, c.embed i '' (incl '' C) = e (i+j) '' C := by
    filter_upwards [(tendsto_add_atTop_nat j).eventually he] with i hi
    obtain ⟨_, hi⟩ := hi
    obtain ⟨_, hm⟩ := hmap i
    rw [image_image]
    exact image_congr fun z _ => (hm (incl z)).trans (hi z).symm
  constructor
  · apply (eventually_atTop.mpr ?_)
    obtain ⟨m, hm⟩ := eventually_atTop.mp align
    refine ⟨m+j, fun i hi => ?_⟩
    have eq := Nat.sub_add_cancel (show j ≤ i by omega)
    have emb := hc.image (c.localDiffeo (i-j)).contMDiff.continuous
    rw [hm (i-j) (by omega), eq] at emb
    exact emb
  · rw [proj] at mass
    apply (tendsto_add_atTop_iff_nat j).mp
    apply mass.congr'
    filter_upwards [align] with i hi
    rw [hrow, hi]

/-- Disjoint compact pieces in finitely many limit charts give the mass of
their union on the actual closed rows. All pieces use the same original
distinguished probability and the same increasing extraction. -/
theorem original_strict_past_mass_of_disjoint_chart_union (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ θ : ℕ → ℕ) (hσ : StrictMono σ) (hθ : StrictMono θ) {n : ℕ}
    (K : Fin n → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (t : (P.originalOpenPairs none).times) (ht : ∀ j, t.val ∈ interior (K j).lim.times)
    (C : ∀ j, Set (K j).lim.Carrier) (hC : ∀ j, IsCompact (C j))
    (e : ∀ j, ℕ → (K j).lim.Carrier → N)
    (he : ∀ j, ∀ᶠ i in atTop, ∃ hi : t.val ∈ ((K j).chart (θ i)).times, ∀ z,
      e j i z = (((K j).chart (θ i)).slice ⟨t.val, hi⟩ ((K j).toCarrier (θ i) z)).val) :
    let R := P.originalOpenPairs none
    let A (j : Fin n) : Set (R.flow.Slice t) :=
      (K j).lim.slice ⟨t.val, interior_subset (ht j)⟩ '' C j
    Pairwise (fun j k => Disjoint (A j) (A k)) →
      (∀ᶠ i in atTop, Pairwise fun j k => Disjoint (e j i '' C j) (e k i '' C k)) ∧
      Tendsto (fun i => (P.sliceKernel t.val (σ (θ i))).real (⋃ j, e j i '' C j)) atTop
        (𝓝 ((R.conjugate.probability t : Measure _).real (⋃ j, A j))) := by
  classical
  intro R A hd
  have pieces (j : Fin n) := P.original_strict_past_mass_on_given_rows full hH σ θ hσ hθ
    (K j) t.val (ht j) (C j) (hC j) (e j) (he j)
  have dis : ∀ᶠ i in atTop, Pairwise fun j k => Disjoint (e j i '' C j) (e k i '' C k) := by
    apply eventually_all.mpr
    intro j
    apply eventually_all.mpr
    intro k
    by_cases eq : j = k
    · exact .of_forall fun _ ne => (ne eq).elim
    have sep := (K j).eventually_disjoint_sliceImages_of_isCompact
      ((P.original_strict_past_setting full hH).comp_strictMono hσ) (K k)
      (ht j) (ht k) (hC j) (hC k) (by
        apply Set.disjoint_left.mpr
        rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
        apply Set.disjoint_left.mp (hd eq) ⟨x, hx, rfl⟩
        refine ⟨y, hy, ?_⟩
        simpa only [RegularChart.toSpaceTime, SpaceTime.mk.injEq, heq_eq_eq, true_and] using hyx)
    filter_upwards [hθ.tendsto_atTop.eventually sep, he j, he k] with i hs hj hk _
    obtain ⟨_, _, distinct⟩ := hs
    obtain ⟨_, ej⟩ := hj
    obtain ⟨_, ek⟩ := hk
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    apply Set.disjoint_left.mp distinct ⟨x, hx, rfl⟩
    refine ⟨y, hy, ?_⟩
    simp only [RegularChart.toSpaceTime, SpaceTime.mk.injEq, heq_eq_eq, true_and]
    exact Subtype.ext ((ek y).symm.trans (hyx.trans (ej x)))
  refine ⟨dis, ?_⟩
  have compact := eventually_all.mpr fun j => (pieces j).1
  have hm (j : Fin n) : MeasurableSet (A j) :=
    ((hC j).image ((K j).lim.continuous_slice _)).measurableSet
  rw [measureReal_iUnion_fintype hd hm]
  apply (tendsto_finsetSum Finset.univ fun j _ => (pieces j).2).congr'
  have hh' : t.val < h := t.property.1
  have depth : Tendsto (fun i => (P.depth (σ (θ i)) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (P.depth_tendsto.comp (hσ.comp hθ).tendsto_atTop)
  filter_upwards [dis, compact, depth.eventually (eventually_ge_atTop (-t.val))] with i hs hc hi
  let k := σ (θ i)
  have ht' : t.val ∈ (closedPoleSlab (P.depth k) h hh).carrier := ⟨by dsimp [k]; linarith, hh'.le⟩
  have hh'' : h ∈ (closedPoleSlab (P.depth k) h hh).carrier := ⟨ht'.1.trans hh'.le, le_rfl⟩
  have hk := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (P.metric k)
    ordConnected_Icc (P.ricciFlow k).locallySmooth t.val ht' h hh'' hh'.le
  let _ : IsProbabilityMeasure (P.sliceKernel t.val k) :=
    hk.isProbabilityMeasure_conjugate le_rfl hh'.le le_rfl (P.pole k)
  let : BorelSpace N := borelSpace_borelOf N
  exact (measureReal_iUnion_fintype (μ := P.sliceKernel t.val k) hs
    (fun j => (hc j).measurableSet)).symm

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
