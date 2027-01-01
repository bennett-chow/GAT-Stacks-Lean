/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularDisjointChartCores
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernel
import RicciFlow.Bamler.MetricFlow.RegularChartMeasure

/-! # A finite family of original charts carrying almost all the initial mass

The charts have the chosen local dimension and the compacts have pairwise
disjoint images. No null-boundary restriction is imposed on those images.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow
open scoped Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u

/-- A regular compact in one slice is covered by finitely many images of
four-dimensional charts that are open in time at the given slice. -/
theorem exists_finite_four_regular_slice_cover {h : ℝ} (F : MetricFlow.{u} (Iio h))
    (s : Iio h) (K : Set (F.Slice s)) (hK : IsCompact K)
    (hreg : ∀ x ∈ K, F.HasLocalDimension ⟨s, x⟩ 4) :
    ∃ (n : ℕ) (φ : Fin n → F.RegularChart), (∀ j, (φ j).dim = 4) ∧
      ∃ hφ : ∀ j, (s : ℝ) ∈ (φ j).openTimes,
        K ⊆ ⋃ j, range ((φ j).slice ⟨s, (hφ j).1⟩) := by
  classical
  have cover (z : K) : ∃ (ψ : F.RegularChart), ψ.dim = 4 ∧
      ∃ ht : (s : ℝ) ∈ ψ.openTimes, z.1 ∈ range (ψ.slice ⟨s, ht.1⟩) := by
    obtain ⟨ψ, hdim, hopen, ⟨x, t⟩, he⟩ := hreg z z.2
    have hts : (t : ℝ) = s := congrArg (fun q : F.SpaceTime => (q.time : ℝ)) he
    have hs : (s : ℝ) ∈ ψ.times := hts ▸ t.2
    have ht : t = ⟨s, hs⟩ := Subtype.ext hts
    subst ht
    exact ⟨ψ, hdim, ⟨hs, hopen⟩, x, (ψ.eq_slice_of_toSpaceTime_eq (t := ⟨s, hs⟩) he).2⟩
  choose ψ hdim ht hcontains using cover
  let A (z : K) := range ((ψ z).slice ⟨s, (ht z).1⟩)
  have hacc := isLeftAccumulationTime_of_ordConnected ordConnected_Iio s (exists_lt s)
  have ho (z : K) : IsOpen (A z) :=
    ((ψ z).isOpenEmbedding_slice (ht z).1 hacc).isOpen_range
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover A ho fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, hcontains ⟨x, hx⟩⟩
  let e := (Fintype.equivFin (↥S)).symm
  refine ⟨_, fun j => ψ (e j).1, fun _ => hdim _, fun _ => ht _, ?_⟩
  intro x hx
  obtain ⟨z, hz, hxA⟩ := mem_iUnion₂.mp (hS hx)
  refine mem_iUnion.mpr ⟨e.symm ⟨z, hz⟩, ?_⟩
  change x ∈ A (e (e.symm ⟨z, hz⟩)).1
  rw [e.apply_symm_apply]
  exact hxA

/-- Finite disjoint compact images can retain any mass strictly below the
mass of the given regular compact set. -/
theorem exists_disjoint_four_regular_chart_cores {h : ℝ} (F : MetricFlow.{u} (Iio h))
    (s : Iio h) (μ : Measure (F.Slice s)) [IsFiniteMeasure μ]
    (B : Set (F.Slice s)) (hB : IsCompact B) (hreg : ∀ x ∈ B, F.HasLocalDimension ⟨s, x⟩ 4)
    {a : ℝ} (ha : a < μ.real B) :
    ∃ (n : ℕ) (φ : Fin n → F.RegularChart), (∀ j, (φ j).dim = 4) ∧
      ∃ (ht : ∀ j, (s : ℝ) ∈ (φ j).openTimes) (K : ∀ j, Set (φ j).Carrier),
        (∀ j, IsCompact (K j)) ∧
        Pairwise (fun i j => Disjoint ((φ i).slice ⟨s, (ht i).1⟩ '' K i)
          ((φ j).slice ⟨s, (ht j).1⟩ '' K j)) ∧
        a < μ.real (⋃ j, (φ j).slice ⟨s, (ht j).1⟩ '' K j) := by
  classical
  obtain ⟨n, φ, hdim, ht, hcov⟩ := exists_finite_four_regular_slice_cover F s B hB hreg
  let f (j : Fin n) := (φ j).slice ⟨s, (ht j).1⟩
  let A (j : Fin n) := range (f j)
  have hacc := isLeftAccumulationTime_of_ordConnected ordConnected_Iio s (exists_lt s)
  have hf (j : Fin n) := (φ j).isOpenEmbedding_slice (ht j).1 hacc
  let δ := (μ.real B - a) / ((n : ℝ) + 1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr ha) (by positivity)
  obtain ⟨C, hC, hdis, hloss⟩ := exists_disjoint_compact_chart_pieces μ A
    (fun j => (hf j).isOpen_range.measurableSet) (fun _ => ENNReal.ofReal δ)
    (fun _ => (ENNReal.ofReal_pos.mpr hδ).ne')
  let K (j : Fin n) := f j ⁻¹' C j
  have him (j : Fin n) : f j '' K j = C j := image_preimage_eq_of_subset (hC j).1
  refine ⟨n, φ, hdim, ht, K, fun j =>
    (hf j).isEmbedding.isInducing.isCompact_preimage' (hC j).2 (hC j).1, ?_, ?_⟩
  · intro i j hij
    change Disjoint (f i '' K i) (f j '' K j)
    rw [him, him]
    exact hdis hij
  · change a < μ.real (⋃ j, f j '' K j)
    simp_rw [him]
    have hsub : (⋃ j, C j) ⊆ ⋃ j, A j := iUnion_mono fun j => (hC j).1
    have hm := measureReal_sdiff (μ := μ) hsub
      (MeasurableSet.iUnion fun j => (hC j).2.measurableSet)
    have hsum : ∑ _ : Fin n, ENNReal.ofReal δ = ENNReal.ofReal ((n : ℝ) * δ) := by
      calc
        _ = ENNReal.ofReal (∑ _ : Fin n, δ) :=
          (ENNReal.ofReal_sum_of_nonneg (fun _ _ => hδ.le)).symm
        _ = _ := by simp
    rw [hsum] at hloss
    have hl := ENNReal.toReal_mono ENNReal.ofReal_ne_top hloss
    rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg n) hδ.le)] at hl
    change μ.real ((⋃ j, A j) \ ⋃ j, C j) ≤ (n : ℝ) * δ at hl
    rw [hm] at hl
    have hstart := measureReal_mono (μ := μ) hcov
    have heq : δ * ((n : ℝ) + 1) = μ.real B - a := by
      dsimp [δ]
      exact div_mul_cancel₀ _ (by positivity)
    change μ.real B ≤ μ.real (⋃ j, A j) at hstart
    nlinarith

end RicciFlow.VolumeDichotomy
