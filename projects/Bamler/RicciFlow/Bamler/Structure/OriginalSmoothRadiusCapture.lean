/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.OriginalSmoothRadiusLimit
import RicciFlow.Bamler.MetricFlow.OriginalSupportCurvatureRadiusLower
import RicciFlow.Bamler.Structure.CurvatureRadiusDenseCapture
/-! # Capturing the smooth locus with fixed dense radius neighborhoods
The actual original atlas and its positive radius limit force the strict-past
smooth locus into every set containing the prescribed dense-center neighborhoods.
No continuous radius or atlas is assumed. The dense set and values stay fixed.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff ENNReal NNReal
universe u v
namespace Bamler.SmoothFlow
open MetricFlow.SmoothConvergence
private local instance {n : ℕ} [NeZero n] : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

private theorem local_capture
    {I : Set ℝ} {X : Type u} [TopologicalSpace X] (𝓢 : RicciFlowSpacetime I X)
    {E O V : Set X} (hO : IsOpen O) (x : O) (hxI : 𝓢.time x.val ∈ interior I)
    (hE : x.val ∈ interior (closure E)) (g : C(O, ℝ≥0∞)) (hg : 0 < g x)
    (hV : ∀ y : O, y.val ∈ E → 0 < g y →
      ∃ Tp > 0, 𝓢.extendedOpenParabolicNbhd y.val (g y) Tp ⊆ V) : x.val ∈ V := by
  classical
  let G : X → ℝ≥0∞ := Function.extend Subtype.val g (fun _ => 0)
  have heq : G ∘ (Subtype.val : O → X) = g :=
    Function.extend_comp Subtype.val_injective _ _
  have hc : ContinuousAt G x.val := hO.isOpenEmbedding_subtypeVal.continuousAt_iff.mp
    (heq.symm ▸ g.continuous.continuousAt)
  have hxG : 0 < G x.val := by
    rw [show G x.val = g x from congrFun heq x]
    exact hg
  apply RicciFlow.Bamler.Structure.mem_of_continuousAt_pos_of_dense_extended_neighborhoods
    𝓢 hxI hE G hc hxG
  filter_upwards [hO.mem_nhds x.2, hc.eventually (Ioi_mem_nhds hxG)] with y hy hp hyE
  have hey : G y = g ⟨y, hy⟩ := congrFun heq ⟨y, hy⟩
  obtain ⟨Tp, hTp, hsub⟩ := hV ⟨y, hy⟩ hyE (hey ▸ hp)
  exact ⟨Tp, hTp, hey.symm ▸ hsub⟩

/-- Every strict-past smooth point is captured by the actual extended ordinary
neighborhoods of the SAME dense original-radius data. The target set may be
arbitrary, and the future heights need not have a positive uniform lower bound. -/
theorem smoothSet_subset_of_dense_original_radius_neighborhoods
    {n : ℕ} [NeZero n] {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {T : ℝ} (hT : ∀ k, IsGreatest (D k).carrier T) (pole : ∀ k, M k)
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf)
    (hfull : Pinf.IsFullyDefinedOn Iinf) (hiInf : OrdConnected Iinf)
    (hleftInf : ∀ t ∈ Iinf, ∃ s ∈ Iinf, s < t)
    (hHInf : Pinf.flow.IsHConcentrated (bamlerHn n))
    (hTInf : IsGreatest Iinf T) (hsingle : Pinf.HasSingletonSlice T) :
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier := fun k =>
      MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
          (hT k) (pole k))
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    ∀ (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) Iinf)
      (E : Set Pinf.flow.SpaceTime) (R : Pinf.flow.SpaceTime → ℝ≥0∞),
      MetricFlowPair.ConvergesWithinOnCompacts P C ∅ →
      Pinf.flow.regularPart ∩ {z | (z.time : ℝ) < T} ⊆ closure E →
      (∀ z ∈ E, ∀ xs : ∀ k, (P (some k)).flow.SpaceTime,
        C.PointConvergesWithin (fun o => (extend z xs o).time)
          (fun o => (extend z xs o).point) ∅ →
        Tendsto (fun k => curvatureRadius (S k) (xs k).point.val (xs k).time)
          atTop (𝓝 (R z))) →
      ∀ (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
        (hcompat : RegularPartsCompatible P),
      ∀ V : Set Pinf.flow.SpaceTime,
      (∀ z : Pinf.flow.regularPart, z.val ∈ E → 0 < R z.val →
        ∃ Tp > 0,
          let 𝓢 := Pinf.flow.regularPartSpacetime (hI none) (hIn none) (hcompat none)
          Subtype.val '' 𝓢.extendedOpenParabolicNbhd z (R z.val) Tp ⊆ V) →
      smoothSet C ∅ hI hIn hcompat ∩ {z | (z.time : ℝ) < T} ⊆ V := by
  classical
  intro sources domains P C E R hconv hDense hdata hI hIn hcompat V hV x hx
  let U := smoothSet C ∅ hI hIn hcompat ∩ {z | (z.time : ℝ) < T}
  obtain ⟨κ, hκ, g, hg, _⟩ := exists_original_radius_limit_on_smoothSet_of_dense_data
    S hi hleft hreg hf hK hT pole Pinf hfull hiInf hleftInf hHInf hTInf hsingle
    C E R hconv hDense hdata hI hIn hcompat
  have hpos : 0 < g ⟨x, hx⟩ := original_radius_limit_pos_of_isSmoothAt
    S hi hleft hf hK hT pole Pinf C hI hIn hcompat x hx.1 hx.2 κ hκ _ (hg.2 ⟨x, hx⟩)
  obtain ⟨C', hS, hiff⟩ := exists_original_singleton_terminal_setting
    hi hleft hf hK hT pole Pinf hfull hiInf hleftInf hHInf hTInf hsingle C hconv
  have hp := hiff id
  rw [Option.map_id] at hp
  have hs (z : Pinf.flow.SpaceTime) :
      IsSmoothAt C' {T} hI hIn hcompat z ↔ IsSmoothAt C ∅ hI hIn hcompat z := by
    constructor
    · rintro ⟨w⟩
      exact ⟨{ w with converges := (hp _ _).mp w.converges }⟩
    · rintro ⟨w⟩
      exact ⟨{ w with converges := (hp _ _).mpr w.converges }⟩
  obtain ⟨hxr, O, hOo, hxO, _hOR, hOs, hOt⟩ := domain_below_of_export
    hS hI hIn hcompat (lemma923_chart_uniform_bounded hS hI hIn hcompat)
      x ((hs x).mpr hx.1) ⟨T, hTInf.1, hx.2⟩
  have hOU : O ⊆ U := by
    intro y hy
    obtain ⟨t, ht, hyt⟩ := hOt y hy
    exact ⟨(hs y).mp (hOs hy), hyt.trans_le (hTInf.2 ht)⟩
  let Oreg : Set Pinf.flow.regularPart := Subtype.val ⁻¹' O
  have hOreg : IsOpen Oreg := hOo.preimage continuous_subtype_val
  let j : Oreg → U := fun y => ⟨y.val.val, hOU y.2⟩
  have hj : Continuous j :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let gO : C(Oreg, ℝ≥0∞) := ⟨fun y => g (j y), g.continuous.comp hj⟩
  let xr : Pinf.flow.regularPart := ⟨x, hxr⟩
  let 𝓢 := Pinf.flow.regularPartSpacetime (hI none) (hIn none) (hcompat none)
  have hxI : 𝓢.time xr ∈ interior Pinf.times := by
    obtain ⟨a, ha, hax⟩ := hleftInf x.time (Pinf.subset x.time.2)
    apply mem_interior_iff_mem_nhds.mpr
    exact mem_of_superset (Ioo_mem_nhds hax hx.2)
      (fun _ ht => hfull (hiInf.out ha hTInf.1 ⟨ht.1.le, ht.2.le⟩))
  have hE : xr ∈ interior (closure ((Subtype.val : Pinf.flow.regularPart → _) ⁻¹' E)) := by
    apply mem_interior_iff_mem_nhds.mpr
    have hopen : IsOpen {y : Pinf.flow.regularPart | (y.val.time : ℝ) < T} :=
      isOpen_Iio.preimage (Pinf.flow.continuous_time.comp continuous_subtype_val)
    filter_upwards [hopen.mem_nhds hx.2] with y hy
    have ho := Pinf.flow.isOpen_regularPart.isOpenMap_subtype_val
    exact ho.preimage_closure_subset_closure_preimage (hDense ⟨y.2, hy⟩)
  change xr ∈ (Subtype.val : Pinf.flow.regularPart → _) ⁻¹' V
  apply local_capture 𝓢 hOreg (⟨xr, hxO⟩ : Oreg) hxI hE gO hpos
  intro y hyE hypos
  have heq : gO y = R y.val.val := hg.1 (j y) hyE
  obtain ⟨Tp, hTp, hsub⟩ := hV y.val hyE (heq ▸ hypos)
  refine ⟨Tp, hTp, ?_⟩
  intro z hz
  exact hsub ⟨z, heq ▸ hz, rfl⟩
end Bamler.SmoothFlow
