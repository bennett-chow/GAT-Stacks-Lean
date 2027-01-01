/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularChartTimeLift
import RicciFlow.Bamler.MetricFlow.RegularPart
/-! # Regular charts and regular points under open time restriction
The actual restricted flow retains the chart manifold, metric and slice maps.
The canonical spacetime inclusion preserves every admissible chart dimension and
hence regularity and the existing least-chart-dimension definition. The open
relative interval and left-accumulation hypotheses supply the natural-topology
bridge; no excluded endpoint regularity or smooth-convergence claim is inferred.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry
open scoped Manifold ContDiff ENNReal
universe u
namespace Bamler.MetricFlow
variable {I J : Set ℝ} {F : MetricFlow.{u} I}
/-- Restrict a regular chart to an open relative interval of the actual flow. -/
def RegularChart.restrictFlowTime (c : F.RegularChart) (hJI : J ⊆ I)
    (hJ : J.OrdConnected) (hopen : IsOpen (Subtype.val ⁻¹' J : Set I))
    (hleft : ∀ t : J, IsLeftAccumulationTime J t) : (F.restrict hJI).RegularChart := by
  refine {
    dim := c.dim
    Carrier := c.Carrier
    times := c.times ∩ J
    ordConnected_times := c.ordConnected_times.inter hJ
    times_subset := inter_subset_right
    metric := c.metric
    isRicciFlowOn := c.isRicciFlowOn.mono inter_subset_left
    slice := fun t => c.slice ⟨t, t.2.1⟩
    isOpenEmbedding := ?_
    localIsometry := fun t => c.localIsometry ⟨t, t.2.1⟩
    heat := fun K hK => c.heat K (hK.trans inter_subset_left)
    conjugate := fun K hK => c.conjugate K (hK.trans inter_subset_left) }
  have ho : IsOpen (Subtype.val ⁻¹' J : Set c.times) :=
    hopen.preimage (continuous_subtype_val.subtype_mk fun t => c.times_subset t.2)
  have hi : IsOpenEmbedding (Set.inclusion (inter_subset_left : c.times ∩ J ⊆ c.times)) := by
    apply IsOpenEmbedding.inclusion
    convert ho using 1
    ext t
    exact ⟨fun h => h.2, fun h => ⟨t.2, h⟩⟩
  let f : c.Carrier × ↥(c.times ∩ J) → F.SpaceTime :=
    fun p => c.toSpaceTime (p.1, ⟨p.2, p.2.2.1⟩)
  have hf : IsOpenEmbedding f :=
    c.isOpenEmbedding_toSpaceTime.comp (IsOpenEmbedding.id.prodMap hi)
  have hm : ∀ p, f p ∈ {x : F.SpaceTime | (x.time : ℝ) ∈ J} :=
    fun p => p.2.2.2
  have hc := IsOpenEmbedding.of_isEmbedding_isOpenMap
    (hf.isEmbedding.codRestrict _ hm) (hf.isOpenMap.codRestrict hm)
  exact (F.restrictSpaceTimeHomeomorph hJI hleft).symm.isOpenEmbedding.comp hc

/-- The actual chart interval is intersected with the restricted flow interval. -/
theorem RegularChart.restrictFlowTime_times (c : F.RegularChart) (hJI : J ⊆ I)
    (hJ : J.OrdConnected) (hopen : IsOpen (Subtype.val ⁻¹' J : Set I))
    (hleft : ∀ t : J, IsLeftAccumulationTime J t) :
    (c.restrictFlowTime hJI hJ hopen hleft).times = c.times ∩ J := rfl

/-- The dimension is unchanged. -/
theorem RegularChart.restrictFlowTime_dim (c : F.RegularChart) (hJI : J ⊆ I)
    (hJ : J.OrdConnected) (hopen : IsOpen (Subtype.val ⁻¹' J : Set I))
    (hleft : ∀ t : J, IsLeftAccumulationTime J t) :
    (c.restrictFlowTime hJI hJ hopen hleft).dim = c.dim := rfl

/-- The entire original metric family is unchanged. -/
theorem RegularChart.restrictFlowTime_metric (c : F.RegularChart) (hJI : J ⊆ I)
    (hJ : J.OrdConnected) (hopen : IsOpen (Subtype.val ⁻¹' J : Set I))
    (hleft : ∀ t : J, IsLeftAccumulationTime J t) :
    (c.restrictFlowTime hJI hJ hopen hleft).metric = c.metric := rfl

/-- The new chart commutes with the canonical time-slab inclusion. -/
theorem RegularChart.restrictFlowTime_toSpaceTime (c : F.RegularChart) (hJI : J ⊆ I)
    (hJ : J.OrdConnected) (hopen : IsOpen (Subtype.val ⁻¹' J : Set I))
    (hleft : ∀ t : J, IsLeftAccumulationTime J t)
    (p : c.Carrier × ↥(c.times ∩ J)) :
    (F.restrictSpaceTimeEquiv hJI
      ((c.restrictFlowTime hJI hJ hopen hleft).toSpaceTime p)).val =
      c.toSpaceTime (p.1, ⟨p.2, p.2.2.1⟩) := rfl

/-- All admissible chart dimensions are preserved and reflected. -/
theorem hasLocalDimension_restrict_iff (hJI : J ⊆ I) (hJ : J.OrdConnected)
    (hopen : IsOpen (Subtype.val ⁻¹' J : Set I))
    (hleft : ∀ t : J, IsLeftAccumulationTime J t)
    (x : (F.restrict hJI).SpaceTime) (n : ℕ) :
    (F.restrict hJI).HasLocalDimension x n ↔
      F.HasLocalDimension (F.restrictSpaceTimeEquiv hJI x).val n := by
  have hn : 𝓝[J] (x.time : ℝ) = 𝓝[I] (x.time : ℝ) := by
    have hm : J ∈ 𝓝[I] (x.time : ℝ) :=
      preimage_coe_mem_nhds_subtype.mp
        (hopen.mem_nhds (show (⟨x.time, hJI x.time.2⟩ : I) ∈ Subtype.val ⁻¹' J from x.time.2))
    simpa only [inter_eq_right.mpr hJI] using (nhdsWithin_inter_of_mem' hm)
  constructor
  · rintro ⟨c, hd, ht, p, hp⟩
    refine ⟨c.liftTimeRestrictionOfLeftAccumulation hopen hleft, hd, ?_, p, ?_⟩
    · exact hn ▸ ht
    · exact congrArg (fun y => (F.restrictSpaceTimeEquiv hJI y).val) hp
  · rintro ⟨c, hd, ht, p, hp⟩
    have htJ : (p.2 : ℝ) ∈ J := by
      have he := congrArg (fun y : F.SpaceTime => (y.time : ℝ)) hp
      change (p.2 : ℝ) = x.time at he
      exact he.symm ▸ x.time.2
    refine ⟨c.restrictFlowTime hJI hJ hopen hleft, hd, ?_,
      (p.1, ⟨p.2, p.2.2, htJ⟩), ?_⟩
    · exact inter_mem ((nhdsWithin_mono _ hJI) ht) self_mem_nhdsWithin
    · apply (F.restrictSpaceTimeEquiv hJI).injective
      apply Subtype.ext
      exact hp

/-- Regularity is equivalent at corresponding actual time-slab points. -/
theorem isRegularPoint_restrict_iff (hJI : J ⊆ I) (hJ : J.OrdConnected)
    (hopen : IsOpen (Subtype.val ⁻¹' J : Set I))
    (hleft : ∀ t : J, IsLeftAccumulationTime J t)
    (x : (F.restrict hJI).SpaceTime) :
    (F.restrict hJI).IsRegularPoint x ↔
      F.IsRegularPoint (F.restrictSpaceTimeEquiv hJI x).val := by
  rw [isRegularPoint_iff_exists_hasLocalDimension, isRegularPoint_iff_exists_hasLocalDimension]
  exact exists_congr fun n => hasLocalDimension_restrict_iff hJI hJ hopen hleft x n

/-- The existing least admissible chart dimension is unchanged, even at singular points. -/
theorem localDimension_restrict (hJI : J ⊆ I) (hJ : J.OrdConnected)
    (hopen : IsOpen (Subtype.val ⁻¹' J : Set I))
    (hleft : ∀ t : J, IsLeftAccumulationTime J t)
    (x : (F.restrict hJI).SpaceTime) :
    (F.restrict hJI).localDimension x =
      F.localDimension (F.restrictSpaceTimeEquiv hJI x).val := by
  unfold localDimension
  congr 1
  exact Set.ext fun n => hasLocalDimension_restrict_iff hJI hJ hopen hleft x n

/-- Strict-past cuts of a left-open interval preserve and reflect regularity. -/
theorem isRegularPoint_restrictOpenPast_iff (hI : I.OrdConnected)
    (hleft : ∀ t ∈ I, ∃ s ∈ I, s < t) (T : ℝ)
    (x : (F.restrict (inter_subset_left : I ∩ Iio T ⊆ I)).SpaceTime) :
    (F.restrict (inter_subset_left : I ∩ Iio T ⊆ I)).IsRegularPoint x ↔
      F.IsRegularPoint (F.restrictSpaceTimeEquiv inter_subset_left x).val := by
  apply isRegularPoint_restrict_iff inter_subset_left (hI.inter ordConnected_Iio)
  · have he : (Subtype.val ⁻¹' (I ∩ Iio T) : Set I) = {t : I | (t : ℝ) < T} := by
      ext t
      exact ⟨fun h => h.2, fun h => ⟨t.2, h⟩⟩
    exact he.symm ▸ isOpen_lt continuous_subtype_val continuous_const
  · intro t
    apply isLeftAccumulationTime_of_ordConnected (hI.inter ordConnected_Iio) t
    obtain ⟨s, hs, hst⟩ := hleft t t.2.1
    exact ⟨⟨s, hs, hst.trans t.2.2⟩, hst⟩

end Bamler.MetricFlow
