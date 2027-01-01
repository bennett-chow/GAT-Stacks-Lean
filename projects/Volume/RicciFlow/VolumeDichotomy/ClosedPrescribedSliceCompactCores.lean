/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularDisjointChartCores

/-! # Disjoint compact mass tests on a prescribed slice atlas

The index and the embedding for each compact come from the supplied atlas.
The union need only carry more than the requested mass.
-/
noncomputable section
open Set MeasureTheory Topology
open scoped ENNReal
namespace RicciFlow.VolumeDichotomy

/-- Every mass level below the mass of the union of prescribed open chart
images is captured by finite disjoint compact pieces of those charts. -/
theorem exists_prescribed_disjoint_compact_slice_pieces
    {X : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {ι : Type*} {Y : ι → Type*} [∀ j, TopologicalSpace (Y j)]
    (f : ∀ j, Y j → X) (hf : ∀ j, IsOpenEmbedding (f j))
    {a : ℝ≥0∞} (ha : a < μ (⋃ j, range (f j))) :
    ∃ (n : ℕ) (j : Fin n → ι) (K : ∀ i, Set (Y (j i))), (∀ i, IsCompact (K i)) ∧
      Pairwise (fun i l => Disjoint (f (j i) '' K i) (f (j l) '' K l)) ∧
      a < μ (⋃ i, f (j i) '' K i) := by
  classical
  have hop := isOpen_iUnion fun j => (hf j).isOpen_range
  obtain ⟨B,hB,hc,hm⟩ := hop.measurableSet.exists_lt_isCompact_of_ne_top (measure_ne_top μ _) ha
  obtain ⟨S,hS⟩ := hc.elim_finite_subcover (fun j => range (f j))
    (fun j => (hf j).isOpen_range) hB
  let n := Fintype.card (↥S)
  let e := (Fintype.equivFin (↥S)).symm
  let j (i : Fin n) := (e i).val
  let A (i : Fin n) := range (f (j i))
  have cover : B ⊆ ⋃ i, A i := by
    intro x hx
    obtain ⟨k,hk,hxk⟩ := mem_iUnion₂.mp (hS hx)
    refine mem_iUnion.mpr ⟨e.symm ⟨k,hk⟩,?_⟩
    change x ∈ range (f (e (e.symm ⟨k,hk⟩)).val)
    rw [e.apply_symm_apply]
    exact hxk
  have haf : a ≠ ∞ := ne_top_of_lt ha
  have hstart : a.toReal < μ.real B := (ENNReal.toReal_lt_toReal haf (measure_ne_top μ _)).mpr hm
  let δ := (μ.real B - a.toReal) / ((n : ℝ) + 1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hstart) (by positivity)
  obtain ⟨C,hC,hdis,hloss⟩ := exists_disjoint_compact_chart_pieces μ A
    (fun i => (hf (j i)).isOpen_range.measurableSet) (fun _ => ENNReal.ofReal δ)
    (fun _ => (ENNReal.ofReal_pos.mpr hδ).ne')
  let K (i : Fin n) := f (j i) ⁻¹' C i
  have him (i : Fin n) : f (j i) '' K i = C i := image_preimage_eq_of_subset (hC i).1
  refine ⟨n,j,K,fun i => (hf (j i)).isEmbedding.isInducing.isCompact_preimage'
    (hC i).2 (hC i).1, ?_, ?_⟩
  · intro i l hil
    rw [him,him]
    exact hdis hil
  · simp_rw [him]
    apply (ENNReal.toReal_lt_toReal haf (measure_ne_top μ _)).mp
    have sub : (⋃ i, C i) ⊆ ⋃ i, A i := iUnion_mono fun i => (hC i).1
    have diff := measureReal_sdiff (μ := μ) sub
      (MeasurableSet.iUnion fun i => (hC i).2.measurableSet)
    have sum : ∑ _ : Fin n, ENNReal.ofReal δ = ENNReal.ofReal ((n : ℝ) * δ) := by
      calc
        _ = ENNReal.ofReal (∑ _ : Fin n, δ) :=
          (ENNReal.ofReal_sum_of_nonneg (fun _ _ => hδ.le)).symm
        _ = _ := by simp
    rw [sum] at hloss
    have hl := ENNReal.toReal_mono ENNReal.ofReal_ne_top hloss
    rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg n) hδ.le)] at hl
    change μ.real ((⋃ i, A i) \ ⋃ i, C i) ≤ (n : ℝ) * δ at hl
    rw [diff] at hl
    have hcov := measureReal_mono (μ := μ) cover
    have eq : δ * ((n : ℝ) + 1) = μ.real B - a.toReal :=
      div_mul_cancel₀ _ (by positivity)
    change a.toReal < μ.real (⋃ i, C i)
    nlinarith only [hδ,eq,hl,hcov]

end RicciFlow.VolumeDichotomy
