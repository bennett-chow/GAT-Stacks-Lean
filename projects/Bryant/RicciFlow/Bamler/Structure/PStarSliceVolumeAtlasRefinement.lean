/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PStarSliceVolumeApproximation
import RicciFlow.Geometry.Measure.LocalIsometryOn
import Mathlib.Order.Disjointed

/-! # Compact volume packings in a covering subatlas

Actual slice transitions refine a finite compact chart packing into finitely
many measurable pieces in selected charts. Inner compact approximation of these
pieces lets a compact-packing bound in the selected atlas control the original
sliceVolume. No compact piece is assumed to fit in a single selected chart.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry DifferentialGeometry.Geometry.Measure
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace RicciFlow.Geometry.RicciFlowSpacetime
variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]

private structure SelectedTransition (𝓢 : RicciFlowSpacetime I 𝓜)
    (A : Set (SpacetimeChart I 𝓜 𝓢.time)) (θ : SpacetimeChart I 𝓜 𝓢.time)
    {t : ℝ} (ht : t ∈ θ.times) where
  chart : SpacetimeChart I 𝓜 𝓢.time
  mem : chart ∈ A
  time_mem : t ∈ chart.times
  domain : Set θ.Carrier
  isOpen_domain : IsOpen domain
  map : θ.Carrier → chart.Carrier
  localDiffeomorph : IsLocalDiffeomorphOn (𝓡 θ.dim) (𝓡 chart.dim) ∞ map domain
  injOn : InjOn map domain
  metric : ∀ y ∈ domain, ∀ v w : TangentSpace (𝓡 θ.dim) y,
    (θ.metric t).inner y v w = (chart.metric t).inner (map y)
      (mfderiv (𝓡 θ.dim) (𝓡 chart.dim) map y v) (mfderiv (𝓡 θ.dim) (𝓡 chart.dim) map y w)
  agrees : ∀ y ∈ domain, chart (map y, ⟨t, time_mem⟩) = θ (y, ⟨t, ht⟩)

private theorem exists_selectedTransition (𝓢 : RicciFlowSpacetime I 𝓜)
    {A : Set (SpacetimeChart I 𝓜 𝓢.time)} (hA : A ⊆ 𝓢.atlas)
    {θ : SpacetimeChart I 𝓜 𝓢.time} (hθ : θ ∈ 𝓢.atlas) {t : ℝ} (ht : t ∈ θ.times)
    (y : θ.Carrier) (hy : ∃ φ ∈ A, θ (y, ⟨t, ht⟩) ∈ 𝓢.chartSliceImage φ t univ) :
    ∃ T : SelectedTransition 𝓢 A θ ht, y ∈ T.domain := by
  obtain ⟨φ, hφ, z, _, htφ, hz⟩ := hy
  obtain ⟨χ, U, J, hU, hyU, _, hJ, _, _, hχ, hm, he⟩ :=
    𝓢.compatible θ hθ φ (hA hφ) (y, ⟨t, ht⟩) (z, ⟨t, htφ⟩) hz.symm
  have htJ : t ∈ J := mem_of_mem_nhdsWithin (θ.times_subset ht) hJ
  refine ⟨⟨φ, hφ, htφ, U, hU, χ, hχ, ?_, ?_, ?_⟩, hyU⟩
  · intro a ha b hb hab
    have heq : θ (a, ⟨t, ht⟩) = θ (b, ⟨t, ht⟩) := by
      rw [he a ha t ht htφ htJ, he b hb t ht htφ htJ, hab]
    exact congrArg Prod.fst (θ.injective heq)
  · intro a ha v w
    exact (hm t htJ a ha v w).symm
  · intro a ha
    exact (he a ha t ht htφ htJ).symm

private theorem compact_selectedTransition_cover (𝓢 : RicciFlowSpacetime I 𝓜)
    {A : Set (SpacetimeChart I 𝓜 𝓢.time)} (hA : A ⊆ 𝓢.atlas)
    {θ : SpacetimeChart I 𝓜 𝓢.time} (hθ : θ ∈ 𝓢.atlas) {t : ℝ} (ht : t ∈ θ.times)
    {K : Set θ.Carrier} (hK : IsCompact K)
    (hcover : ∀ y ∈ K, ∃ φ ∈ A, θ (y, ⟨t, ht⟩) ∈ 𝓢.chartSliceImage φ t univ) :
    ∃ (m : ℕ) (T : Fin m → SelectedTransition 𝓢 A θ ht), K ⊆ ⋃ a, (T a).domain := by
  classical
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun T : SelectedTransition 𝓢 A θ ht => T.domain)
    (fun T => T.isOpen_domain) (fun y hy => by
      obtain ⟨T, hT⟩ := exists_selectedTransition 𝓢 hA hθ ht y (hcover y hy)
      exact mem_iUnion.mpr ⟨T, hT⟩)
  let e := Fintype.equivFin s
  refine ⟨Fintype.card s, fun a => (e.symm a).val, ?_⟩
  intro y hy
  obtain ⟨T, hTs, hyT⟩ := mem_iUnion₂.mp (hs hy)
  exact mem_iUnion.mpr ⟨e ⟨T, hTs⟩, by simpa only [Equiv.symm_apply_apply] using hyT⟩

/-- Compact chart-packing bounds in a selected subatlas covering the time-t
part of S bound the actual slice volume, with no regularity assumption on S. -/
theorem sliceVolume_le_of_compact_chart_packings_on_covering_subatlas
    (𝓢 : RicciFlowSpacetime I 𝓜) {t : ℝ} {S : Set 𝓜} {B : ℝ≥0∞}
    (A : Set (SpacetimeChart I 𝓜 𝓢.time)) (hA : A ⊆ 𝓢.atlas)
    (hcover : ∀ x ∈ S, 𝓢.time x = t → ∃ φ ∈ A, x ∈ 𝓢.chartSliceImage φ t univ)
    (hcompact : ∀ (k : ℕ) (φ : Fin k → SpacetimeChart I 𝓜 𝓢.time),
      (∀ j, φ j ∈ A) → (∀ j, t ∈ (φ j).times) →
      ∀ K : ∀ j, Set (φ j).Carrier, (∀ j, IsCompact (K j)) →
      (∀ j, 𝓢.chartSliceImage (φ j) t (K j) ⊆ S) →
      (Pairwise fun j l => Disjoint (𝓢.chartSliceImage (φ j) t (K j))
        (𝓢.chartSliceImage (φ l) t (K l))) →
      (∑ j, riemannianVolumeMeasure (𝓡 (φ j).dim) (φ j).Carrier
        ((φ j).metric t) (K j)) ≤ B) :
    𝓢.sliceVolume t S ≤ B := by
  classical
  apply sliceVolume_le_of_compact_chart_packings
  intro k θ hθ ht K hK hKS hdisj
  have hc (j : Fin k) := compact_selectedTransition_cover 𝓢 hA (hθ j) (ht j) (hK j)
    (fun y hy => hcover _ (hKS j ⟨y, hy, ht j, rfl⟩) (𝓢.time_chart_apply _ _))
  choose m T hT using hc
  let ι := Σ j : Fin k, Fin (m j)
  let μ (j : Fin k) := riemannianVolumeMeasure (𝓡 (θ j).dim) (θ j).Carrier ((θ j).metric t)
  let P (q : ι) : Set (θ q.1).Carrier :=
    K q.1 ∩ disjointed (fun a => (T q.1 a).domain) q.2
  have hPU (q : ι) : P q ⊆ (T q.1 q.2).domain :=
    inter_subset_right.trans (disjointed_subset _ _)
  have hPm (q : ι) : @MeasurableSet _ (borel (θ q.1).Carrier) (P q) := by
    let _ : MeasurableSpace (θ q.1).Carrier := borel (θ q.1).Carrier
    let _ : BorelSpace (θ q.1).Carrier := ⟨rfl⟩
    apply (hK q.1).isClosed.measurableSet.inter
    rw [disjointed_eq_inter_compl]
    exact (T q.1 q.2).isOpen_domain.measurableSet.inter
      (MeasurableSet.iInter fun a => MeasurableSet.iInter fun _ =>
        (T q.1 a).isOpen_domain.measurableSet.compl)
  have hPvol (q : ι) : μ q.1 (P q) ≠ ⊤ := by
    let _ : MeasurableSpace (θ q.1).Carrier := borel (θ q.1).Carrier
    let _ : IsFiniteMeasureOnCompacts (μ q.1) :=
      riemannianVolumeMeasure_isFiniteMeasureOnCompacts ((θ q.1).metric t)
    exact ne_of_lt ((measure_mono inter_subset_left).trans_lt (hK q.1).measure_lt_top)
  have hsum : (∑ j, μ j (K j)) = ∑ q : ι, μ q.1 (P q) := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro j _
    have hpart : K j = ⋃ a : Fin (m j), P ⟨j, a⟩ := by
      change K j = ⋃ a, K j ∩ disjointed (fun b => (T j b).domain) a
      rw [← inter_iUnion, iUnion_disjointed, inter_eq_left.mpr (hT j)]
    rw [hpart, measure_iUnion, tsum_fintype]
    · intro a b hab
      exact (disjoint_disjointed _ hab).mono inter_subset_right inter_subset_right
    · exact fun a => hPm ⟨j, a⟩
  have hPdisj : Pairwise fun q r : ι => Disjoint
      (𝓢.chartSliceImage (θ q.1) t (P q)) (𝓢.chartSliceImage (θ r.1) t (P r)) := by
    rintro ⟨j, a⟩ ⟨l, b⟩ hne
    by_cases hjl : j = l
    · subst l
      have hab : a ≠ b := fun he => hne (by subst b; rfl)
      refine Set.disjoint_left.mpr ?_
      rintro x ⟨y, hy, hty, hyx⟩ ⟨z, hz, htz, hzx⟩
      have hyz : y = z := congrArg Prod.fst ((θ j).injective (hyx.trans hzx.symm))
      subst z
      exact Set.disjoint_left.mp (disjoint_disjointed (fun a => (T j a).domain) hab)
        hy.2 hz.2
    · refine (hdisj hjl).mono ?_ ?_
      · rintro x ⟨y, hy, hty, rfl⟩
        exact ⟨y, hy.1, hty, rfl⟩
      · rintro x ⟨y, hy, hty, rfl⟩
        exact ⟨y, hy.1, hty, rfl⟩
  let C := ∀ q : ι, {Q : Set (θ q.1).Carrier // Q ⊆ P q ∧ IsCompact Q}
  let Q₀ : C := fun _ => ⟨∅, empty_subset _, isCompact_empty⟩
  have happrox (q : ι) : μ q.1 (P q) = ⨆ Q : C, μ q.1 (Q q).val := by
    let _ : MeasurableSpace (θ q.1).Carrier := borel (θ q.1).Carrier
    let _ : BorelSpace (θ q.1).Carrier := ⟨rfl⟩
    let _ : Measure.Regular (μ q.1) := riemannianVolumeMeasure_regular ((θ q.1).metric t)
    rw [(hPm q).measure_eq_iSup_isCompact_of_ne_top (hPvol q)]
    refine le_antisymm (iSup_le fun V => iSup_le fun hVP => iSup_le fun hV => ?_)
      (iSup_le fun Q => ?_)
    · let Q : C := Function.update Q₀ q ⟨V, hVP, hV⟩
      exact le_iSup_of_le Q (by simp only [Q, Function.update_self]; exact le_rfl)
    · exact le_iSup_of_le (Q q).val (le_iSup_of_le (Q q).property.1
        (le_iSup_of_le (Q q).property.2 le_rfl))
  rw [hsum]
  calc
    (∑ q : ι, μ q.1 (P q)) = ∑ q : ι, ⨆ Q : C, μ q.1 (Q q).val :=
      Finset.sum_congr rfl fun q _ => happrox q
    _ = ⨆ Q : C, ∑ q : ι, μ q.1 (Q q).val := by
      apply ENNReal.finsetSum_iSup
      intro Q V
      refine ⟨fun q => ⟨(Q q).val ∪ (V q).val,
        union_subset (Q q).property.1 (V q).property.1,
        (Q q).property.2.union (V q).property.2⟩, fun q => ?_⟩
      exact ⟨measure_mono subset_union_left, measure_mono subset_union_right⟩
    _ ≤ B := iSup_le fun Q => by
      let φ (q : ι) := (T q.1 q.2).chart
      let L (q : ι) : Set (φ q).Carrier := (T q.1 q.2).map '' (Q q).val
      have hQU (q : ι) : (Q q).val ⊆ (T q.1 q.2).domain :=
        (Q q).property.1.trans (hPU q)
      have hLc (q : ι) : IsCompact (L q) :=
        (Q q).property.2.image_of_continuousOn
          ((T q.1 q.2).localDiffeomorph.contMDiffOn.continuousOn.mono (hQU q))
      have himage (q : ι) : 𝓢.chartSliceImage (φ q) t (L q) ⊆
          𝓢.chartSliceImage (θ q.1) t (P q) := by
        rintro x ⟨_, ⟨y, hy, rfl⟩, htx, hx⟩
        exact ⟨y, (Q q).property.1 hy, ht q.1,
          ((T q.1 q.2).agrees y (hQU q hy)).symm.trans hx⟩
      have hvol (q : ι) : μ q.1 (Q q).val =
          riemannianVolumeMeasure (𝓡 (φ q).dim) (φ q).Carrier ((φ q).metric t) (L q) := by
        let _ : MeasurableSpace (θ q.1).Carrier := borel (θ q.1).Carrier
        let _ : BorelSpace (θ q.1).Carrier := ⟨rfl⟩
        exact riemannianVolumeMeasure_image_eq_of_injOn_local_isometry
          ((θ q.1).metric t) ((φ q).metric t) (T q.1 q.2).map
          ⟨(T q.1 q.2).domain, (T q.1 q.2).isOpen_domain⟩
          (T q.1 q.2).localDiffeomorph (T q.1 q.2).injOn (T q.1 q.2).metric
          (Q q).property.2.isClosed.measurableSet (hQU q)
      let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
      calc
        (∑ q : ι, μ q.1 (Q q).val) = ∑ q : ι,
            riemannianVolumeMeasure (𝓡 (φ q).dim) (φ q).Carrier ((φ q).metric t) (L q) :=
          Finset.sum_congr rfl fun q _ => hvol q
        _ = ∑ a : Fin (Fintype.card ι), riemannianVolumeMeasure (𝓡 (φ (e a)).dim)
            (φ (e a)).Carrier ((φ (e a)).metric t) (L (e a)) := (e.sum_comp _).symm
        _ ≤ B := hcompact _ (fun a => φ (e a)) (fun a => (T (e a).1 (e a).2).mem)
          (fun a => (T (e a).1 (e a).2).time_mem) (fun a => L (e a)) (fun a => hLc (e a))
          (fun a x hx => hKS (e a).1 (by
            obtain ⟨y, hy, hty, hyx⟩ := himage (e a) hx
            exact ⟨y, hy.1, hty, hyx⟩))
          (fun a b hab => (hPdisj (fun h => hab (e.injective h))).mono
            (himage (e a)) (himage (e b)))

end RicciFlow.Geometry.RicciFlowSpacetime
