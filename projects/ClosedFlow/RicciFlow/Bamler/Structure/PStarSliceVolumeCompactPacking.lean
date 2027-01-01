/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothConvergence
import RicciFlow.Bamler.Spacetime.SliceTopology
import Mathlib.Topology.Separation.Hausdorff

/-!
# Compact chart packings inside an open slice set

A finite disjoint family of compact chart pieces has total Riemannian volume
at most the actual slice volume of any relatively open set containing their
images. In the original Hausdorff slice topology, separate the compact images
by open neighborhoods, pull these back to the charts, and use the defining
supremum over open chart packings. No normality assumption or volume-measure
identification is needed. Relative openness of the target is essential.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry
open scoped Manifold ENNReal

namespace RicciFlow.Geometry.RicciFlowSpacetime
universe u
variable {I : Set ℝ} {M : Type u} [TopologicalSpace M]

private theorem exists_open_disjoint_supersets {X ι : Type*}
    [TopologicalSpace X] [T2Space X] [Finite ι]
    (A : ι → Set X) (hA : ∀ i, IsCompact (A i))
    (hd : Pairwise fun i j => Disjoint (A i) (A j))
    {O : Set X} (hO : IsOpen O) (hAO : ∀ i, A i ⊆ O) :
    ∃ W : ι → Set X, (∀ i, IsOpen (W i)) ∧ (∀ i, A i ⊆ W i) ∧
      (∀ i, W i ⊆ O) ∧ Pairwise fun i j => Disjoint (W i) (W j) := by
  classical
  have hpair (i j : ι) : ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ A i ⊆ U ∧
      A j ⊆ V ∧ (i ≠ j → Disjoint U V) := by
    by_cases hij : i = j
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _,
        fun hne => (hne hij).elim⟩
    · obtain ⟨U, V, hU, hV, hi, hj, hUV⟩ :=
        SeparatedNhds.of_isCompact_isCompact (hA i) (hA j) (hd hij)
      exact ⟨U, V, hU, hV, hi, hj, fun _ => hUV⟩
  choose U V hU hV hAU hAV hUV using hpair
  let W (i : ι) := (O ∩ ⋂ j, U i j) ∩ ⋂ j, V j i
  refine ⟨W, fun i => (hO.inter (isOpen_iInter_of_finite (hU i))).inter
    (isOpen_iInter_of_finite fun j => hV j i), ?_, fun _ _ hz => hz.1.1, ?_⟩
  · intro i z hz
    exact ⟨⟨hAO i hz, mem_iInter.mpr fun j => hAU i j hz⟩,
      mem_iInter.mpr fun j => hAV j i hz⟩
  · intro i j hij
    exact (hUV i j hij).mono (fun _ hz => mem_iInter.mp hz.1.2 j)
      (fun _ hz => mem_iInter.mp hz.2 i)

/-- Finite disjoint compact pieces in actual atlas charts have total volume at
most the slice volume of a containing set open in the original slice topology. -/
theorem sum_compact_chart_volume_le_sliceVolume_of_isOpen
    (𝓢 : RicciFlowSpacetime I M) {t : ℝ} {S : Set M}
    (hS : IsOpen (((↑) : 𝓢.slice t → M) ⁻¹' S))
    {k : ℕ} (φ : Fin k → SpacetimeChart I M 𝓢.time)
    (hφ : ∀ j, φ j ∈ 𝓢.atlas) (ht : ∀ j, t ∈ (φ j).times)
    (K : ∀ j, Set (φ j).Carrier) (hK : ∀ j, IsCompact (K j))
    (hKS : ∀ j, 𝓢.chartSliceImage (φ j) t (K j) ⊆ S)
    (hdisj : Pairwise fun j l => Disjoint (𝓢.chartSliceImage (φ j) t (K j))
      (𝓢.chartSliceImage (φ l) t (K l))) :
    (∑ j, riemannianVolumeMeasure (𝓡 (φ j).dim) (φ j).Carrier
      ((φ j).metric t) (K j)) ≤ 𝓢.sliceVolume t S := by
  let : T2Space M := 𝓢.t2Space
  let f (j : Fin k) : (φ j).Carrier → 𝓢.slice t := 𝓢.chartSliceMap (ht j)
  let A (j : Fin k) : Set (𝓢.slice t) := f j '' K j
  have hf (j : Fin k) : Continuous (f j) := (𝓢.isOpenEmbedding_chartSliceMap (ht j)).continuous
  have hA (j : Fin k) : IsCompact (A j) := (hK j).image (hf j)
  have hAO (j : Fin k) : A j ⊆ ((↑) : 𝓢.slice t → M) ⁻¹' S := by
    rintro z ⟨y, hy, rfl⟩
    exact hKS j ⟨y, hy, ht j, rfl⟩
  have hAdisj : Pairwise fun j l => Disjoint (A j) (A l) := by
    intro j l hjl
    apply disjoint_left.mpr
    rintro z ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
    exact disjoint_left.mp (hdisj hjl) ⟨a, ha, ht j, rfl⟩
      ⟨b, hb, ht l, congrArg Subtype.val hba⟩
  obtain ⟨W, hWopen, hAW, hWO, hWdisj⟩ :=
    exists_open_disjoint_supersets A hA hAdisj hS hAO
  let U (j : Fin k) : Set (φ j).Carrier := f j ⁻¹' W j
  have hU (j : Fin k) : IsOpen (U j) := (hWopen j).preimage (hf j)
  have hKU (j : Fin k) : K j ⊆ U j := fun _ hy => hAW j (mem_image_of_mem (f j) hy)
  have hUS (j : Fin k) : 𝓢.chartSliceImage (φ j) t (U j) ⊆ S := by
    rintro z ⟨y, hy, hty, rfl⟩
    exact hWO j hy
  have hUdisj : Pairwise fun j l => Disjoint (𝓢.chartSliceImage (φ j) t (U j))
      (𝓢.chartSliceImage (φ l) t (U l)) := by
    intro j l hjl
    apply disjoint_left.mpr
    rintro z ⟨a, ha, hta, haz⟩ ⟨b, hb, htb, hbz⟩
    have hab : f j a = f l b := Subtype.ext (haz.trans hbz.symm)
    exact disjoint_left.mp (hWdisj hjl) (hab ▸ ha) hb
  calc
    _ ≤ ∑ j, riemannianVolumeMeasure (𝓡 (φ j).dim) (φ j).Carrier
        ((φ j).metric t) (U j) := Finset.sum_le_sum fun j _ => measure_mono (hKU j)
    _ ≤ 𝓢.sliceVolume t S := le_iSup_of_le k (le_iSup_of_le φ (le_iSup_of_le hφ (le_iSup_of_le ht
      (le_iSup_of_le U (le_iSup_of_le hU (le_iSup_of_le hUS (le_iSup_of_le hUdisj le_rfl)))))))

end RicciFlow.Geometry.RicciFlowSpacetime
