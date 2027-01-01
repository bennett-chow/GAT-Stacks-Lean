/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PStarSliceVolumeFiniteFamily
import RicciFlow.Bamler.Structure.PStarSliceVolumeAtlasRefinement
import RicciFlow.Bamler.MetricFlow.ConvergenceChartAtlas
import RicciFlow.Bamler.MetricFlow.PointConvergenceSubsequence

/-! # P-star volume control on the actual smooth limit set

The compactness paper's actual subsequential convergence atlas, compact packing
transfer, and refinement to the full regular atlas give a slice-volume bound on
any subset of the smooth limit set in the smaller P-star rectangle. The time is
below the top; no convergence atlas for the entire regular set is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open RicciFlow.Geometry
open scoped ENNReal NNReal
universe u v
namespace Bamler.MetricFlow.SmoothConvergence
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (P o).flow) A}

/-- Actual enlarged stage P-star volume control bounds every part of the
smaller limit P-star slice lying in the smooth limit set, strictly below the top. -/
theorem sliceVolume_le_of_eventually_parabolicNeighborhood_sliceVolume_le
    {H : ℝ≥0} (hS : Setting P C J H)
    (x : ∀ o, (P o).flow.SpaceTime)
    (hx : C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅)
    {t : ℝ} (htop : ∃ s ∈ (P none).times, t < s)
    {A₀ A₁ m₀ m₁ p₀ p₁ : ℝ≥0} (hA : A₀ < A₁) (hm : m₀ < m₁) (hp : p₀ < p₁)
    (hbase₀ : ((x none).time : ℝ) - m₀ ∈ (P none).times)
    (hbase₁ : ((x none).time : ℝ) - m₁ ∈ (P none).times)
    {S : Set (P none).flow.regularPart} {B : ℝ≥0∞} :
    let hI := hS.ordConnected_times
    let hIn := fun o => hS.nontrivial_times o ⟨_, (x o).time.2⟩
    let hc := hS.regularPartsCompatible'
    let 𝓢 := regularSpacetime (P := P) hI hIn hc
    (∀ z ∈ S, (𝓢 none).time z = t → z.val ∈ smoothSet C J hI hIn hc) →
    (S ⊆ ((↑) : (P none).flow.regularPart → (P none).flow.SpaceTime) ⁻¹'
      (P none).flow.parabolicNeighborhood (x none) A₀ m₀ p₀ hbase₀) →
    (∀ᶠ i in atTop, ∃ hb : ((x (some i)).time : ℝ) - m₁ ∈ (P (some i)).times,
      (𝓢 (some i)).sliceVolume t
        (((↑) : (P (some i)).flow.regularPart → (P (some i)).flow.SpaceTime) ⁻¹'
          (P (some i)).flow.parabolicNeighborhood (x (some i)) A₁ m₁ p₁ hb) ≤ B) →
    (𝓢 none).sliceVolume t S ≤ B := by
  classical
  intro hI hIn hc 𝓢 hsm hmem hB
  obtain ⟨σ, hσ, ι, _, K, hcover, _, _, _, _, hopen⟩ :=
    thm921_atlas_of_setting_isOpen hS hI hIn hc id strictMono_id
  let D := range (fun α => (K α).lim.toRegularPartChart)
  apply (𝓢 none).sliceVolume_le_of_compact_chart_packings_on_covering_subatlas D
  · rintro φ ⟨α, rfl⟩
    exact ⟨(K α).lim, rfl⟩
  · intro z hz hzt
    have hzX : z.val ∈ smoothSet C J hI hIn hc ∩
        {w | ∃ s ∈ I none, (w.time : ℝ) < s} := by
      refine ⟨hsm z hz hzt, ?_⟩
      obtain ⟨s, hs, hts⟩ := htop
      exact ⟨s, (P none).subset hs, by change (𝓢 none).time z < s; rw [hzt]; exact hts⟩
    rw [← hcover] at hzX
    obtain ⟨α, ⟨p, ⟨s, hs⟩⟩, he⟩ := mem_iUnion.mp hzX
    have hst : s = t := by
      have hh := congrArg (fun w : (P none).flow.SpaceTime => (w.time : ℝ)) he
      exact hh.trans hzt
    subst s
    have hto : t ∈ (K α).lim.toRegularPartChart.times :=
      ⟨hs, mem_nhdsWithin_of_mem_nhds ((hopen α).mem_nhds hs)⟩
    exact ⟨(K α).lim.toRegularPartChart, ⟨α, rfl⟩, p, mem_univ _, hto, Subtype.ext he⟩
  · intro k φ hφ ht Q hQ hQS hd
    choose a ha using hφ
    have he : φ = fun j => (K (a j)).lim.toRegularPartChart := funext fun j => (ha j).symm
    subst φ
    have hti (j : Fin k) : t ∈ interior (K (a j)).lim.times :=
      (hopen (a j)).interior_eq.symm ▸ (ht j).1
    have hdisj : Pairwise fun j l => Disjoint
        ((fun q => (K (a j)).lim.toSpaceTime (q, ⟨t, interior_subset (hti j)⟩)) '' Q j)
        ((fun q => (K (a l)).lim.toSpaceTime (q, ⟨t, interior_subset (hti l)⟩)) '' Q l) := by
      intro j l hjl
      apply disjoint_left.mpr
      rintro z ⟨p, hp, rfl⟩ ⟨q, hq, heq⟩
      exact disjoint_left.mp (hd hjl) ⟨p, hp, ht j, rfl⟩
        ⟨q, hq, ht l, Subtype.ext heq⟩
    have hsmall (j : Fin k) :
        (fun q => (K (a j)).lim.toSpaceTime (q, ⟨t, interior_subset (hti j)⟩)) '' Q j ⊆
          (P none).flow.parabolicNeighborhood (x none) A₀ m₀ p₀ hbase₀ := by
      rintro z ⟨q, hq, rfl⟩
      exact hmem (hQS j ⟨q, hq, ht j, rfl⟩)
    exact sum_volume_le_of_eventually_parabolicNeighborhood_sliceVolume_le
      (hS.comp_strictMono hσ) (fun o => x (o.map σ)) (hx.comp_strictMono hσ)
      (fun j => K (a j)) hti Q hQ hdisj hA hm hp hbase₀ hbase₁ hsmall
      (hσ.tendsto_atTop.eventually hB)

end Bamler.MetricFlow.SmoothConvergence
