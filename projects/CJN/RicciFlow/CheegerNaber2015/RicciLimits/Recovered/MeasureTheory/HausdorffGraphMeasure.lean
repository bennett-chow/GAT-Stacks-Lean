/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.MeasureTheory.HausdorffMeasureLimit

/-! Weak measure limits are transported by the actual limiting graph. -/

noncomputable section
open Set Metric Filter TopologicalSpace MeasureTheory
open scoped Topology NNReal ENNReal
namespace MeasureTheory.FiniteMeasure

private theorem map_comap_of_graph_coupling
    {A B : Type*} [MetricSpace A] [MetricSpace B]
    [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A]
    [BorelSpace (A × B)]
    (L : NonemptyCompacts A) (j : L → B) (hj : Continuous j)
    (ρ : FiniteMeasure (A × B)) (μ : FiniteMeasure A) (ν : FiniteMeasure B)
    (hfst : ρ.map Prod.fst = μ) (hsnd : ρ.map Prod.snd = ν)
    (hfull : (ρ : Measure (A × B)) (range fun x : L => ((x : A), j x)) =
      (ρ : Measure (A × B)) univ) :
    (μ.comap (Subtype.val : L → A)).map j = ν := by
  let k : L → A × B := fun x => ((x : A), j x)
  have hk : Topology.IsClosedEmbedding k :=
    (continuous_subtype_val.prodMk hj).isClosedEmbedding
      (fun x y h => Subtype.ext (congrArg Prod.fst h))
  have hnull : (ρ : Measure (A × B)) (range k)ᶜ = 0 := by
    rw [measure_compl hk.isClosed_range.measurableSet (measure_ne_top _ _), hfull,
      tsub_self]
  have hmap : (ρ.comap k).map k = ρ := by
    apply FiniteMeasure.toMeasure_injective
    simp only [toMeasure_map, toMeasure_comap, hk.measurableEmbedding.map_comap]
    exact Measure.restrict_eq_self_of_ae_mem hnull
  have hleft : (ρ.comap k).map (Subtype.val : L → A) = μ := by
    rw [← hfst]
    conv_rhs => rw [← hmap]
    apply FiniteMeasure.toMeasure_injective
    simp only [toMeasure_map]
    rw [Measure.map_map measurable_fst hk.continuous.measurable]
    rfl
  have hright : (ρ.comap k).map j = ν := by
    rw [← hsnd]
    conv_rhs => rw [← hmap]
    apply FiniteMeasure.toMeasure_injective
    simp only [toMeasure_map]
    rw [Measure.map_map measurable_snd hk.continuous.measurable]
    rfl
  have hcomap : μ.comap (Subtype.val : L → A) = ρ.comap k := by
    rw [← hleft]
    apply FiniteMeasure.toMeasure_injective
    change (((ρ : Measure (A × B)).comap k).map (Subtype.val : L → A)).comap
      (Subtype.val : L → A) = _
    exact (MeasurableEmbedding.subtype_coe L.isCompact.measurableSet).comap_map _
  rw [hcomap, hright]

/-- If the original joint graphs converge to a continuous map on a compact
limit, the two weak finite-measure limits are related by that same map.
The source measures may vary in mass, including zero. -/
theorem map_comap_of_tendsto_compact_graphs
    (X : ℕ → Type*) [∀ n, TopologicalSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, Nonempty (X n)] [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    {A B : Type*} [MetricSpace A] [MetricSpace B] [CompactSpace A] [CompactSpace B]
    [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]
    (e : ∀ n, X n → A) (f : ∀ n, X n → B)
    (he : ∀ n, Continuous (e n)) (hf : ∀ n, Continuous (f n))
    (L : NonemptyCompacts A) (j : L → B) (hj : Continuous j)
    (σ : ∀ n, FiniteMeasure (X n)) (μ : FiniteMeasure A) (ν : FiniteMeasure B)
    (hμ : Tendsto (fun n => (σ n).map (e n)) atTop (𝓝 μ))
    (hν : Tendsto (fun n => (σ n).map (f n)) atTop (𝓝 ν))
    (hG : Tendsto (fun n => hausdorffDist (range fun x => (e n x, f n x))
      (range fun x : L => ((x : A), j x))) atTop (𝓝 0)) :
    (μ.comap (Subtype.val : L → A)).map j = ν := by
  let gs : ℕ → NonemptyCompacts (A × B) := fun n =>
    ⟨⟨range (fun x => (e n x, f n x)), isCompact_range ((he n).prodMk (hf n))⟩,
      range_nonempty _⟩
  let G : NonemptyCompacts (A × B) :=
    ⟨⟨range (fun x : L => ((x : A), j x)), isCompact_range (continuous_subtype_val.prodMk hj)⟩,
      range_nonempty _⟩
  let ρs := fun n => (σ n).map (fun x => (e n x, f n x))
  have hρmass (n : ℕ) : (ρs n).mass = ((σ n).map (e n)).mass := by
    simp only [mass, ρs, map_apply _ ((he n).prodMk (hf n)).measurable MeasurableSet.univ,
      map_apply _ (he n).measurable MeasurableSet.univ, preimage_univ]
  obtain ⟨C, hC⟩ := hμ.mass.bddAbove_range
  have hbound (n : ℕ) : (ρs n).mass ≤ C := (hρmass n) ▸ hC (mem_range_self n)
  have hfull (n : ℕ) : (ρs n : Measure (A × B)) (gs n : Set (A × B)) =
      (ρs n : Measure (A × B)) univ := by
    simp only [ρs, toMeasure_map]
    rw [Measure.map_apply ((he n).prodMk (hf n)).measurable (gs n).isCompact.measurableSet,
      Measure.map_apply ((he n).prodMk (hf n)).measurable MeasurableSet.univ]
    congr 1
    exact preimage_range (fun x => (e n x, f n x))
  obtain ⟨ρ, φ, hφ, hρ, _, hρG⟩ :=
    exists_tendsto_subseq_of_hausdorff_of_mass_le
      (F := gs) (L := G) (tendsto_iff_dist_tendsto_zero.mpr hG) ρs hbound hfull
  have hfst : ρ.map Prod.fst = μ := by
    apply tendsto_nhds_unique _ (hμ.comp hφ.tendsto_atTop)
    have hh := tendsto_map_of_tendsto_of_continuous _ _ hρ continuous_fst
    apply hh.congr
    intro n
    apply FiniteMeasure.toMeasure_injective
    simp only [toMeasure_map, Function.comp_apply, ρs]
    rw [Measure.map_map measurable_fst ((he (φ n)).prodMk (hf (φ n))).measurable]
    rfl
  have hsnd : ρ.map Prod.snd = ν := by
    apply tendsto_nhds_unique _ (hν.comp hφ.tendsto_atTop)
    have hh := tendsto_map_of_tendsto_of_continuous _ _ hρ continuous_snd
    apply hh.congr
    intro n
    apply FiniteMeasure.toMeasure_injective
    simp only [toMeasure_map, Function.comp_apply, ρs]
    rw [Measure.map_map measurable_snd ((he (φ n)).prodMk (hf (φ n))).measurable]
    rfl
  exact map_comap_of_graph_coupling L j hj ρ μ ν hfst hsnd hρG
end MeasureTheory.FiniteMeasure
