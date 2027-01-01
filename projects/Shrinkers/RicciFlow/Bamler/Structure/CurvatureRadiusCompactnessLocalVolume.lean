/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PStarSliceVolumeCompactPacking
import RicciFlow.Bamler.MetricFlow.ChartRealizationProofPaper
import RicciFlow.Geometry.Measure.LocalIsometryOn
import RicciFlow.LinearAlgebra.BilinearIsometry
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.ManifoldDerivative

/-! # Chartwise isometries give lower bounds for actual slice volume

An injective map into a regular slice which is locally a smooth isometry in
regular charts preserves the volumes of compact pieces. Finite compact
packings and inner regularity give the lower bound for the actual slice
volume. All relative openness is in the original slice topology.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal
universe u v
namespace Bamler.MetricFlow

private theorem measure_compact_le_of_local_packings
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [Measure.Regular μ]
    {K : Set X} (hK : IsCompact K) {k : ℕ} (W : Fin k → Set X)
    (hW : ∀ j, IsOpen (W j)) (hcover : K ⊆ ⋃ j, W j) {B : ℝ≥0∞}
    (hpack : ∀ C : Fin k → Set X, (∀ j, IsCompact (C j)) →
      (∀ j, C j ⊆ K ∩ W j) → (Pairwise fun i j => Disjoint (C i) (C j)) →
      (∑ j, μ (C j)) ≤ B) : μ K ≤ B := by
  classical
  let D : Fin k → Set X := disjointed (fun j => K ∩ W j)
  have hDsub (j : Fin k) : D j ⊆ K ∩ W j := disjointed_subset _ j
  have hDm (j : Fin k) : MeasurableSet (D j) := by
    change MeasurableSet (disjointed (fun j => K ∩ W j) j)
    rw [disjointed_eq_inter_compl]
    exact (hK.measurableSet.inter (hW j).measurableSet).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        (hK.measurableSet.inter (hW i).measurableSet).compl)
  have hDfinite (j : Fin k) : μ (D j) ≠ (∞ : ℝ≥0∞) :=
    ne_top_of_le_ne_top hK.measure_ne_top (measure_mono ((hDsub j).trans inter_subset_left))
  have hDK : (⋃ j, D j) = K := by
    rw [show (⋃ j, D j) = ⋃ j, K ∩ W j from iUnion_disjointed,
      ← inter_iUnion, inter_eq_left.mpr hcover]
  let C := ∀ j, {Q : Set X // Q ⊆ D j ∧ IsCompact Q}
  let C₀ : C := fun _ => ⟨∅, empty_subset _, isCompact_empty⟩
  have happrox (j : Fin k) : μ (D j) = ⨆ Q : C, μ (Q j).val := by
    rw [(hDm j).measure_eq_iSup_isCompact_of_ne_top (hDfinite j)]
    refine le_antisymm (iSup_le fun Q => iSup_le fun hQD => iSup_le fun hQ => ?_)
      (iSup_le fun Q => ?_)
    · let Q' : C := Function.update C₀ j ⟨Q, hQD, hQ⟩
      exact le_iSup_of_le Q' (by simp only [Q', Function.update_self]; exact le_rfl)
    · exact le_iSup_of_le (Q j).val (le_iSup_of_le (Q j).property.1
        (le_iSup_of_le (Q j).property.2 le_rfl))
  calc
    μ K = ∑ j, μ (D j) := by
      rw [← hDK, measure_iUnion (disjoint_disjointed _) hDm, tsum_fintype]
    _ = ∑ j, ⨆ Q : C, μ (Q j).val := Finset.sum_congr rfl fun j _ => happrox j
    _ = ⨆ Q : C, ∑ j, μ (Q j).val := by
      apply ENNReal.finsetSum_iSup
      intro Q R
      refine ⟨fun j => ⟨(Q j).val ∪ (R j).val,
        union_subset (Q j).property.1 (R j).property.1,
        (Q j).property.2.union (R j).property.2⟩, fun j => ?_⟩
      exact ⟨measure_mono subset_union_left, measure_mono subset_union_right⟩
    _ ≤ B := iSup_le fun Q => hpack (fun j => (Q j).val)
      (fun j => (Q j).property.2) (fun j => (Q j).property.1.trans (hDsub j))
      (fun i j hij => (disjoint_disjointed _ hij).mono
        (Q i).property.1 (Q j).property.1)

variable {I : Set ℝ} {F : MetricFlow.{u} I} {t : ℝ} {m : ℕ} {N : Type v}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [IsManifold (𝓡 m) ∞ N]

private structure LocalSliceChart (g : SmoothRiemannianMetric (𝓡 m) N)
    (c : N → F.SpaceTime) (U : Set N) (t : ℝ) where
  chart : F.RegularChart
  W : Set N
  isOpen : IsOpen W
  subset : W ⊆ U
  map : N → chart.Carrier
  time_mem : t ∈ chart.openTimes
  localDiffeomorph : IsLocalDiffeomorphOn (𝓡 m) (𝓡 chart.dim) ∞ map W
  represents : ∀ y ∈ W, c y = chart.toSpaceTime (map y, ⟨t, time_mem.1⟩)
  metric : ∀ y ∈ W, ∀ e₁ e₂ : TangentSpace (𝓡 m) y,
    (chart.metric t).inner (map y) (mfderiv (𝓡 m) (𝓡 chart.dim) map y e₁)
      (mfderiv (𝓡 m) (𝓡 chart.dim) map y e₂) = g.inner y e₁ e₂

private theorem exists_localSliceChart (g : SmoothRiemannianMetric (𝓡 m) N)
    {c : N → F.SpaceTime} {U : Set N} (hreg : ∀ y ∈ U, c y ∈ F.regularPart)
    {y : N} (φ : F.RegularChart) (hdim : φ.dim = m) (W : Set N)
    (hW : IsOpen W) (hy : y ∈ W) (hWU : W ⊆ U)
    (χ : N → φ.Carrier) (hχ : ContMDiffOn (𝓡 m) (𝓡 φ.dim) ∞ χ W)
    (ht : t ∈ φ.times)
    (hc : ∀ y' ∈ W, c y' = φ.toSpaceTime (χ y', ⟨t, ht⟩) ∧
      ∀ e₁ e₂ : TangentSpace (𝓡 m) y',
        (φ.metric t).inner (χ y') (mfderiv (𝓡 m) (𝓡 φ.dim) χ y' e₁)
          (mfderiv (𝓡 m) (𝓡 φ.dim) χ y' e₂) = g.inner y' e₁ e₂) :
    ∃ L : LocalSliceChart g c U t, y ∈ L.W := by
  have hop : t ∈ φ.openTimes := φ.mem_openTimes_of_isRegularPoint (χ y, ⟨t, ht⟩)
    ((hc y hy).1 ▸ hreg y (hWU hy))
  have hdiff : IsLocalDiffeomorphOn (𝓡 m) (𝓡 φ.dim) ∞ χ W :=
    hχ.isLocalDiffeomorphOn_of_isInvertible_mfderiv hW (by simp) fun z hz =>
      isInvertible_of_injective_of_finrank_eq (by
        change Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) =
          Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim))
        simp only [finrank_euclideanSpace_fin, hdim])
        ((injective_iff_map_eq_zero (mfderiv (𝓡 m) (𝓡 φ.dim) χ z)).2 fun e he => by
          by_contra h0
          have h1 := (hc z hz).2 e e
          rw [he] at h1
          simp only [map_zero] at h1
          exact (g.pos z e h0).ne' h1.symm)
  exact ⟨⟨φ, W, hW, hWU, χ, hop, hdiff, fun z hz => (hc z hz).1,
    fun z hz => (hc z hz).2⟩, hy⟩

private theorem LocalSliceChart.isOpen_map_image
    {g : SmoothRiemannianMetric (𝓡 m) N} {c : N → F.SpaceTime} {U : Set N}
    (L : LocalSliceChart g c U t) : IsOpen (L.map '' L.W) := by
  let V : TopologicalSpace.Opens N := ⟨L.W, L.isOpen⟩
  have h := (isLocalDiffeomorph_restrict_open V L.localDiffeomorph).isOpen_range
  have he : range (fun z : V => L.map z) = L.map '' L.W := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, y.property, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  exact he ▸ h

/-- An injective map into a regular slice which is chartwise a smooth isometry
has domain volume at most the actual slice volume of its image. Equal local
dimensions imply the necessary local diffeomorphisms by the inverse function
theorem. No nonempty-domain or global slice-manifold identification is needed. -/
theorem volume_le_regularPartSpacetime_sliceVolume_of_chartwise_isometry
    {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart,
      φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    {t : ℝ} {m : ℕ} {N : Type v} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) N] [IsManifold (𝓡 m) ∞ N]
    [T2Space N] [SigmaCompactSpace N] (g : SmoothRiemannianMetric (𝓡 m) N)
    {c : N → F.SpaceTime} {U : Set N} (hU : IsOpen U) (hinj : InjOn c U)
    (hreg : ∀ y ∈ U, c y ∈ F.regularPart)
    (hchart : ∀ y ∈ U, ∃ φ : F.RegularChart, φ.dim = m ∧
      ∃ W : Set N, IsOpen W ∧ y ∈ W ∧ W ⊆ U ∧
      ∃ χ : N → φ.Carrier, ContMDiffOn (𝓡 m) (𝓡 φ.dim) ∞ χ W ∧
      ∃ hφ : t ∈ φ.times,
        ∀ y' ∈ W, c y' = φ.toSpaceTime (χ y', ⟨t, hφ⟩) ∧
          ∀ e₁ e₂ : TangentSpace (𝓡 m) y',
            (φ.metric t).inner (χ y') (mfderiv (𝓡 m) (𝓡 φ.dim) χ y' e₁)
              (mfderiv (𝓡 m) (𝓡 φ.dim) χ y' e₂) = g.inner y' e₁ e₂) :
    riemannianVolumeMeasure (𝓡 m) N g U ≤
      (F.regularPartSpacetime hI hIn hcompat).sliceVolume t
        (((↑) : F.regularPart → F.SpaceTime) ⁻¹' (c '' U)) := by
  classical
  let _ : MeasurableSpace N := borel N
  let _ : BorelSpace N := ⟨rfl⟩
  let μ := riemannianVolumeMeasure (𝓡 m) N g
  let _ : Measure.Regular μ := riemannianVolumeMeasure_regular g
  let 𝓢 := F.regularPartSpacetime hI hIn hcompat
  let S := ((↑) : F.regularPart → F.SpaceTime) ⁻¹' (c '' U)
  have hlocal (y : U) : ∃ L : LocalSliceChart g c U t, (y : N) ∈ L.W := by
    obtain ⟨φ, hdim, W, hW, hy, hWU, χ, hχ, ht, hc⟩ := hchart y y.property
    exact exists_localSliceChart g hreg φ hdim W hW hy hWU χ hχ ht hc
  choose L hL using hlocal
  have hS : IsOpen (((↑) : 𝓢.slice t → F.regularPart) ⁻¹' S) := by
    have he : ((↑) : 𝓢.slice t → F.regularPart) ⁻¹' S =
        ⋃ y : U, 𝓢.chartSliceMap (φ := (L y).chart.toRegularPartChart) (L y).time_mem ''
          ((L y).map '' (L y).W) := by
      ext z
      constructor
      · rintro ⟨y, hy, he⟩
        refine mem_iUnion.mpr ⟨⟨y, hy⟩, (L ⟨y, hy⟩).map y,
          ⟨y, hL ⟨y, hy⟩, rfl⟩, ?_⟩
        exact Subtype.ext (Subtype.ext
          (((L ⟨y, hy⟩).represents y (hL ⟨y, hy⟩)).symm.trans he))
      · intro hz
        obtain ⟨y, a, ⟨w, hw, rfl⟩, rfl⟩ := mem_iUnion.mp hz
        exact ⟨w, (L y).subset hw, (L y).represents w hw⟩
    rw [he]
    exact isOpen_iUnion fun y =>
      (𝓢.isOpenEmbedding_chartSliceMap (φ := (L y).chart.toRegularPartChart)
        (L y).time_mem).isOpenMap _ (L y).isOpen_map_image
  change μ U ≤ 𝓢.sliceVolume t S
  rw [hU.measure_eq_iSup_isCompact μ]
  refine iSup_le fun K => iSup_le fun hKU => iSup_le fun hK => ?_
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun y : U => (L y).W)
    (fun y => (L y).isOpen) (fun y hy => mem_iUnion.mpr ⟨⟨y, hKU hy⟩, hL ⟨y, hKU hy⟩⟩)
  let e := (Fintype.equivFin s).symm
  let Q (j : Fin (Fintype.card s)) := L (e j).val
  have hcover : K ⊆ ⋃ j, (Q j).W := by
    intro y hy
    obtain ⟨z, hz⟩ := mem_iUnion.mp (hs hy)
    obtain ⟨hz, hyW⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨Fintype.equivFin s ⟨z, hz⟩, by simpa [Q, e] using hyW⟩
  apply measure_compact_le_of_local_packings μ hK (fun j => (Q j).W)
    (fun j => (Q j).isOpen) hcover
  intro C hC hCW hdisj
  have hCW' (j) : C j ⊆ (Q j).W := (hCW j).trans inter_subset_right
  have hCU (j) : C j ⊆ U := (hCW' j).trans (Q j).subset
  have hinjχ (j) : InjOn (Q j).map (Q j).W := by
    intro a ha b hb he
    apply hinj ((Q j).subset ha) ((Q j).subset hb)
    rw [(Q j).represents a ha, (Q j).represents b hb, he]
  have hvol (j) : μ (C j) = riemannianVolumeMeasure (𝓡 (Q j).chart.dim)
      (Q j).chart.Carrier ((Q j).chart.metric t) ((Q j).map '' C j) :=
    Geometry.Measure.riemannianVolumeMeasure_image_eq_of_injOn_local_isometry
      g ((Q j).chart.metric t) (Q j).map ⟨(Q j).W, (Q j).isOpen⟩
      (Q j).localDiffeomorph (hinjχ j) (fun y hy a b => ((Q j).metric y hy a b).symm)
      (hC j).measurableSet (hCW' j)
  have hcompact (j) : IsCompact ((Q j).map '' C j) :=
    (hC j).image_of_continuousOn
      ((Q j).localDiffeomorph.contMDiffOn.continuousOn.mono (hCW' j))
  have hsubset (j) : 𝓢.chartSliceImage (Q j).chart.toRegularPartChart t
      ((Q j).map '' C j) ⊆ S := by
    rintro z ⟨a, ⟨y, hy, rfl⟩, ht, rfl⟩
    exact ⟨y, hCU j hy, (Q j).represents y (hCW' j hy)⟩
  have hd : Pairwise fun i j => Disjoint
      (𝓢.chartSliceImage (Q i).chart.toRegularPartChart t ((Q i).map '' C i))
      (𝓢.chartSliceImage (Q j).chart.toRegularPartChart t ((Q j).map '' C j)) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro z ⟨a, ⟨x, hx, rfl⟩, htx, hxz⟩ ⟨b, ⟨y, hy, rfl⟩, hty, hyz⟩
    have hxy : x = y := hinj (hCU i hx) (hCU j hy)
      (((Q i).represents x (hCW' i hx)).trans
        ((congrArg Subtype.val (hxz.trans hyz.symm)).trans
          ((Q j).represents y (hCW' j hy)).symm))
    exact disjoint_left.mp (hdisj hij) (hxy ▸ hx) hy
  calc
    (∑ j, μ (C j)) = ∑ j, riemannianVolumeMeasure (𝓡 (Q j).chart.dim)
        (Q j).chart.Carrier ((Q j).chart.metric t) ((Q j).map '' C j) :=
      Finset.sum_congr rfl fun j _ => hvol j
    _ ≤ 𝓢.sliceVolume t S := 𝓢.sum_compact_chart_volume_le_sliceVolume_of_isOpen hS
      (fun j => (Q j).chart.toRegularPartChart) (fun j => ⟨(Q j).chart, rfl⟩)
      (fun j => (Q j).time_mem) (fun j => (Q j).map '' C j) hcompact hsubset hd

end Bamler.MetricFlow
