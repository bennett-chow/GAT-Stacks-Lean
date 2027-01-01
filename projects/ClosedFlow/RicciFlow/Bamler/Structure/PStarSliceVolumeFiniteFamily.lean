/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PStarSliceVolumeConvergence
import RicciFlow.Bamler.Structure.PStarSliceVolumeContainment
import RicciFlow.Bamler.Structure.PStarSliceVolumeDisjointness
import RicciFlow.Bamler.Structure.PStarSliceVolumeCompactPacking
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhoodSlice

/-! # Finite compact convergence-chart packings in P-star slices

An actual stage regular-spacetime P-star slice bound controls a finite disjoint
family of compact limit-chart pieces in a smaller P-star rectangle. Stage
compactness, disjointness, containment, and the finite-sum bound are derived.
The original-flow producer of the stage bound and refinement of the entire
limit atlas are separate steps toward Bamler III `Lem_tdrrm_h`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry
open scoped Manifold ENNReal NNReal
universe u v
namespace Bamler.MetricFlow.SmoothConvergence

private theorem isOpen_regular_slice_pstar {I' : Set ℝ} (F : MetricFlow.{u} I')
    (hI : I'.OrdConnected) (hIn : I'.Nontrivial)
    (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (x : F.SpaceTime) (A m p : ℝ≥0) (hb : (x.time : ℝ) - m ∈ I') (t : ℝ) :
    let S := F.regularPartSpacetime hI hIn hc
    IsOpen (((↑) : S.slice t → F.regularPart) ⁻¹'
      (((↑) : F.regularPart → F.SpaceTime) ⁻¹' F.parabolicNeighborhood x A m p hb)) := by
  intro S
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨_, ⟨φ, rfl⟩, ⟨q, ⟨s, hs⟩⟩, hq⟩ := S.exists_mem_range z.val
  have hst : s = t := (φ.toRegularPartChart.time_eq_of_apply_eq hq).symm.trans z.2
  subst s
  let f : φ.Carrier → S.slice t := S.chartSliceMap hs
  let U : Set φ.Carrier := {y | φ.toSpaceTime (y, ⟨t, hs.1⟩) ∈
    F.parabolicNeighborhood x A m p hb}
  have hU : IsOpen U :=
    (F.isOpen_parabolicNeighborhood_slice x A m p hb ⟨t, φ.times_subset hs.1⟩).preimage
      (φ.continuous_slice ⟨t, hs.1⟩)
  have hfq : f q = z := Subtype.ext hq
  have hqU : q ∈ U := by
    change (φ.toRegularPartChart (q, ⟨t, hs⟩)).val ∈
      F.parabolicNeighborhood x A m p hb
    simpa only [hq, mem_preimage] using hz
  refine mem_of_superset (((S.isOpenEmbedding_chartSliceMap hs).isOpenMap U hU).mem_nhds
    ⟨q, hqU, hfq⟩) ?_
  rintro w ⟨y, hy, rfl⟩
  exact hy

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (P o).flow) A}

/-- A genuine bound for enlarged stage P-star slice volumes bounds every
finite disjoint compact limit-chart packing in the smaller rectangle. -/
theorem sum_volume_le_of_eventually_parabolicNeighborhood_sliceVolume_le
    {H : ℝ≥0} (hS : Setting P C J H)
    (x : ∀ o, (P o).flow.SpaceTime)
    (hx : C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅)
    {k : ℕ} (K : Fin k → ConvergenceChart P C J)
    {t : ℝ} (ht : ∀ j, t ∈ interior (K j).lim.times)
    (Q : ∀ j, Set (K j).lim.Carrier) (hQ : ∀ j, IsCompact (Q j))
    (hdisj : Pairwise fun j l => Disjoint
      ((fun q => (K j).lim.toSpaceTime (q, ⟨t, interior_subset (ht j)⟩)) '' Q j)
      ((fun q => (K l).lim.toSpaceTime (q, ⟨t, interior_subset (ht l)⟩)) '' Q l))
    {A₀ A₁ m₀ m₁ p₀ p₁ : ℝ≥0} (hA : A₀ < A₁) (hm : m₀ < m₁) (hp : p₀ < p₁)
    (hbase₀ : ((x none).time : ℝ) - m₀ ∈ (P none).times)
    (hbase₁ : ((x none).time : ℝ) - m₁ ∈ (P none).times)
    (hmem : ∀ j, (fun q => (K j).lim.toSpaceTime (q, ⟨t, interior_subset (ht j)⟩)) '' Q j ⊆
      (P none).flow.parabolicNeighborhood (x none) A₀ m₀ p₀ hbase₀)
    {B : ℝ≥0∞} :
    let 𝓢 := regularSpacetime (P := P) hS.ordConnected_times
      (fun o => hS.nontrivial_times o ⟨_, (x o).time.2⟩) hS.regularPartsCompatible'
    (∀ᶠ i in atTop, ∃ hb : ((x (some i)).time : ℝ) - m₁ ∈ (P (some i)).times,
      (𝓢 (some i)).sliceVolume t
        (((↑) : (P (some i)).flow.regularPart → (P (some i)).flow.SpaceTime) ⁻¹'
          (P (some i)).flow.parabolicNeighborhood (x (some i)) A₁ m₁ p₁ hb) ≤ B) →
    (∑ j, riemannianVolumeMeasure (𝓡 (K j).lim.dim) (K j).lim.Carrier
      ((K j).lim.metric t) (Q j)) ≤ B := by
  intro 𝓢 hB
  have hbase : ∀ᶠ i in atTop, ((x (some i)).time : ℝ) - m₁ ∈ (P (some i)).times :=
    hB.mono fun _ hi => hi.choose
  have hcontain := eventually_all.mpr fun j =>
    (K j).eventually_sliceImage_subset_parabolicNeighborhood_of_isCompact hS.converges
      (hS.ordConnected_times none) x hx (interior_subset (ht j)) (hQ j)
      hA hm hp hbase₀ hbase₁ hbase (hmem j)
  have hemb := eventually_all.mpr fun j => (K j).eventually_embedding
  have hpair : ∀ᶠ i in atTop, ∀ j l : Fin k, j ≠ l →
      ∃ (hj : t ∈ ((K j).chart i).times) (hl : t ∈ ((K l).chart i).times),
        Disjoint ((fun q => ((K j).chart i).toSpaceTime ((K j).toCarrier i q, ⟨t, hj⟩)) '' Q j)
          ((fun q => ((K l).chart i).toSpaceTime ((K l).toCarrier i q, ⟨t, hl⟩)) '' Q l) := by
    apply eventually_all.mpr
    intro j
    apply eventually_all.mpr
    intro l
    by_cases hjl : j = l
    · exact .of_forall fun _ hne => (hne hjl).elim
    · exact ((K j).eventually_disjoint_sliceImages_of_isCompact hS (K l)
        (ht j) (ht l) (hQ j) (hQ l) (hdisj hjl)).mono fun _ hi _ => hi
  apply le_of_tendsto (tendsto_finsetSum _ fun j _ =>
    (K j).tendsto_volume_image_of_isCompact (interior_subset (ht j)) (hQ j))
  filter_upwards [hB, hcontain, hemb, hpair] with i hi hci hei hdi
  obtain ⟨hb, hi⟩ := hi
  let φ (j : Fin k) := ((K j).chart i).toRegularPartChart
  let U (j : Fin k) : Set (φ j).Carrier := (K j).toCarrier i '' Q j
  have hti (j : Fin k) : t ∈ (φ j).times :=
    ⟨(hei j).1 (interior_subset (ht j)), mem_nhdsWithin_of_mem_nhds
      (mem_of_superset (mem_interior_iff_mem_nhds.mp (ht j)) (hei j).1)⟩
  have hUi (j : Fin k) : IsCompact (U j) := (hQ j).image (hei j).2.2.contMDiff.continuous
  have hsub (j : Fin k) : (𝓢 (some i)).chartSliceImage (φ j) t (U j) ⊆
      ((↑) : (P (some i)).flow.regularPart → (P (some i)).flow.SpaceTime) ⁻¹'
        (P (some i)).flow.parabolicNeighborhood (x (some i)) A₁ m₁ p₁ hb := by
    rintro z ⟨y, ⟨q, hq, rfl⟩, hty, rfl⟩
    obtain ⟨_, _, hc⟩ := hci j
    exact hc ⟨q, hq, rfl⟩
  have hd : Pairwise fun j l => Disjoint ((𝓢 (some i)).chartSliceImage (φ j) t (U j))
      ((𝓢 (some i)).chartSliceImage (φ l) t (U l)) := by
    intro j l hjl
    apply disjoint_left.mpr
    rintro z ⟨_, ⟨a, ha, rfl⟩, _, hea⟩ ⟨_, ⟨b, hb', rfl⟩, _, heb⟩
    obtain ⟨_, _, hdjl⟩ := hdi j l hjl
    exact disjoint_left.mp hdjl ⟨a, ha, rfl⟩
      ⟨b, hb', congrArg Subtype.val (heb.trans hea.symm)⟩
  exact ((𝓢 (some i)).sum_compact_chart_volume_le_sliceVolume_of_isOpen
    (isOpen_regular_slice_pstar (P (some i)).flow (hS.ordConnected_times (some i))
      (hS.nontrivial_times (some i) ⟨_, (x (some i)).time.2⟩)
      (hS.regularPartsCompatible' (some i)) (x (some i)) A₁ m₁ p₁ hb t)
    φ (fun j => ⟨(K j).chart i, rfl⟩) hti U hUi hsub hd).trans hi

end Bamler.MetricFlow.SmoothConvergence
