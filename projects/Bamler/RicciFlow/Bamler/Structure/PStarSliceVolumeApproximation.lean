/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothConvergence
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # Compact chart packings control the actual slice volume

The definition of slice volume uses finite disjoint open chart pieces. Inner
regularity of each actual Riemannian chart measure permits simultaneous compact
approximation of such a family. Thus a uniform bound for finite compact chart
packings bounds that original slice volume. Refinement into a selected atlas of
convergence charts is a separate step in the application to `Lem_tdrrm_h`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal
universe u
namespace RicciFlow.Geometry.RicciFlowSpacetime

/-- A bound for every finite family of disjoint compact pieces in actual atlas
charts bounds the slice volume defined using open chart pieces. No regularity
of the set S or finiteness of the bound is required. -/
theorem sliceVolume_le_of_compact_chart_packings
    {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] (𝓢 : RicciFlowSpacetime I 𝓜)
    {t : ℝ} {S : Set 𝓜} {B : ℝ≥0∞}
    (hcompact : ∀ (k : ℕ) (φ : Fin k → SpacetimeChart I 𝓜 𝓢.time),
      (∀ j, φ j ∈ 𝓢.atlas) → (∀ j, t ∈ (φ j).times) →
      ∀ K : ∀ j, Set (φ j).Carrier, (∀ j, IsCompact (K j)) →
      (∀ j, 𝓢.chartSliceImage (φ j) t (K j) ⊆ S) →
      (Pairwise fun j l => Disjoint (𝓢.chartSliceImage (φ j) t (K j))
        (𝓢.chartSliceImage (φ l) t (K l))) →
      (∑ j, riemannianVolumeMeasure (𝓡 (φ j).dim) (φ j).Carrier
        ((φ j).metric t) (K j)) ≤ B) :
    𝓢.sliceVolume t S ≤ B := by
  classical
  refine iSup_le fun k => iSup_le fun φ => iSup_le fun hφ => iSup_le fun ht =>
    iSup_le fun U => iSup_le fun hU => iSup_le fun hUS => iSup_le fun hdisj => ?_
  let μ (j : Fin k) := riemannianVolumeMeasure (𝓡 (φ j).dim) (φ j).Carrier ((φ j).metric t)
  let C := ∀ j, {K : Set (φ j).Carrier // K ⊆ U j ∧ IsCompact K}
  let K₀ : C := fun _ => ⟨∅, empty_subset _, isCompact_empty⟩
  have hμ (j : Fin k) : μ j (U j) = ⨆ K : C, μ j (K j).val := by
    let _ : MeasurableSpace (φ j).Carrier := borel (φ j).Carrier
    let _ : BorelSpace (φ j).Carrier := ⟨rfl⟩
    let _ : Measure.Regular (μ j) := riemannianVolumeMeasure_regular ((φ j).metric t)
    rw [(hU j).measure_eq_iSup_isCompact (μ j)]
    refine le_antisymm (iSup_le fun Q => iSup_le fun hQU => iSup_le fun hQ => ?_)
      (iSup_le fun K => ?_)
    · let K : C := Function.update K₀ j ⟨Q, hQU, hQ⟩
      exact le_iSup_of_le K (by simp only [K, Function.update_self]; exact le_rfl)
    · exact le_iSup_of_le (K j).val (le_iSup_of_le (K j).property.1
        (le_iSup_of_le (K j).property.2 le_rfl))
  calc
    (∑ j, μ j (U j)) = ∑ j, ⨆ K : C, μ j (K j).val :=
      Finset.sum_congr rfl fun j _ => hμ j
    _ = ⨆ K : C, ∑ j, μ j (K j).val := by
      apply ENNReal.finsetSum_iSup
      intro K L
      refine ⟨fun j => ⟨(K j).val ∪ (L j).val,
        union_subset (K j).property.1 (L j).property.1,
        (K j).property.2.union (L j).property.2⟩, fun j => ?_⟩
      exact ⟨measure_mono subset_union_left, measure_mono subset_union_right⟩
    _ ≤ B := iSup_le fun K => by
      have himage (j : Fin k) : 𝓢.chartSliceImage (φ j) t (K j).val ⊆
          𝓢.chartSliceImage (φ j) t (U j) := by
        rintro x ⟨y, hy, hty, rfl⟩
        exact ⟨y, (K j).property.1 hy, hty, rfl⟩
      exact hcompact k φ hφ ht (fun j => (K j).val) (fun j => (K j).property.2)
        (fun j => (himage j).trans (hUS j))
        (fun j l hjl => (hdisj hjl).mono (himage j) (himage l))

end RicciFlow.Geometry.RicciFlowSpacetime
