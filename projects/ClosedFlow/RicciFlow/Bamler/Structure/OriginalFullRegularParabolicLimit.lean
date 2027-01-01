/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalExtendedParabolicLimit
import RicciFlow.Bamler.MetricFlow.ChartDensityTimeRestriction
import RicciFlow.Bamler.MetricFlow.SmoothSetTimeRestriction
import RicciFlow.Bamler.MetricFlow.RegularSupremumTimeRestriction
/-! # Original-data full regular parabolic limits
The original regular spacetime carries the full finite/infinite ordinary neighborhood,
its smooth-convergence inclusion, unscathedness, curvature bound and both guarded
endpoint conclusions, including every original heat-kernel pole later than the endpoint.
-/

set_option autoImplicit false
noncomputable section
universe u v
open Set Filter MeasureTheory Topology DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume RicciFlow.Bamler.Structure
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal
namespace Bamler.SmoothFlow
open MetricFlow MetricFlow.Correspondence MetricFlow.SmoothConvergence
private local instance {n : ℕ} [NeZero n] :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
/-- Original Ricci/kernel/convergence data produce one full regular neighborhood,
with all original later-pole kernel limits under both endpoint guards. Explicit
Nash/Pstar/slab/wait/source-admission inputs remain part of this construction theorem. -/
theorem original_full_regular_parabolic_limit
    {n : ℕ} [NeZero n] {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → RealTimeInterval} (Q : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, (D k).carrier.OrdConnected)
    (hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (Q k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (Q k).base.metric (D k).carrier (K k))
    {a T τ₀ Y : ℝ} (A Tm δ : ℝ≥0) (hδ : 0 < δ)
    (hT : ∀ k, IsGreatest (D k).carrier T) (pole x : ∀ k, M k)
    (t : ∀ k, ↥((D k).carrier ∩ Iio T))
    (hslab : ∀ᶠ k in atTop, Icc a T ⊆ (D k).carrier)
    (hwait : a ≤ T - Tm - 2 * δ) (hτ : (δ : ℝ) ≤ τ₀) (hpast : a ≤ T - τ₀)
    (hN : ∀ᶠ k in atTop,
      -Y ≤ pointedNashEntropy (Q k).base.metric (K k) (T - τ₀) T (pole k))
    (hmem : ∀ᶠ k in atTop, ∃ hb : T - Tm ∈ (D k).carrier,
      (⟨⟨t k, (t k).2.1⟩, x k⟩ : (metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).SpaceTime) ∈
        (metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).parabolicNeighborhood
          ⟨⟨T, (hT k).1⟩, pole k⟩ A Tm 0 hb)
    {L : ℝ≥0∞}
    (hrlimit : Tendsto (fun k => curvatureRadius (Q k) (x k) (t k)) atTop (𝓝 L))
    (hL : 0 < L)
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf)
    (hfull : Pinf.IsFullyDefinedOn Iinf) (hiInf : Iinf.OrdConnected)
    (hleftInf : ∀ s ∈ Iinf, ∃ q ∈ Iinf, q < s)
    (hHInf : Pinf.flow.IsHConcentrated (bamlerHn n))
    (hTInf : IsGreatest Iinf T) (hsingle : Pinf.HasSingletonSlice T) :
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier := fun k =>
      MetricFlowPair.ofConjugateHeatFlowSupport
      ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
        (hT k) (pole k))
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    let src : ∀ k, (sources k).flow.SpaceTime := fun k =>
      (ricciFlowHeatKernelSupportRegularChart
      (hi k) (hleft k) (hf k) (hK k) (hT k) (pole k)).toSpaceTime (x k, t k)
    ∀ C : Correspondence.{u, v} (fun o => (P o).flow) Iinf,
      MetricFlowPair.ConvergesWithinOnCompacts P C ∅ →
      ∀ (xInf : Pinf.flow.SpaceTime) (_htInf : (xInf.time : ℝ) < T),
        C.PointConvergesWithin (fun o => (extend (P := P) xInf src o).time)
          (fun o => (extend (P := P) xInf src o).point) ∅ →
        ∃ (tm : ∀ o, T ∈ (P o).times)
          (hsub : ∀ o, Subsingleton ((P o).flow.Slice ⟨T, tm o⟩)),
          let C' := C.insertPoint T subset_rfl hTInf.1 tm hsub
          ∃ (hOI : ∀ o, (P o).times.OrdConnected) (hOIn : ∀ o, (P o).times.Nontrivial)
            (hOC : RegularPartsCompatible P),
            Setting P C' {T} (bamlerHn n) ∧ xInf ∈ smoothSet C' {T} hOI hOIn hOC ∧
            ∃ h : xInf ∈ Pinf.flow.regularPart,
              ∃ Tstar ∈ Ioc 0 (T - xInf.time), ENNReal.ofReal Tstar ≤ L ^ (2 : ℕ) ∧
                let S := Pinf.flow.regularPartSpacetime (hOI none) (hOIn none) (hOC none)
                Subtype.val '' S.extendedOpenParabolicNbhd ⟨xInf, h⟩ L Tstar ⊆
                  smoothSet C' {T} hOI hOIn hOC ∧
                S.IsExtendedOpenUnscathed ⟨xInf, h⟩ L Tstar ∧
                S.RmBoundedOn (S.extendedOpenParabolicNbhd ⟨xInf, h⟩ L Tstar)
                  ((L ^ (2 : ℕ))⁻¹).toReal ∧
                (ENNReal.ofReal Tstar < L ^ (2 : ℕ) → (xInf.time : ℝ) + Tstar < T →
                  (∀ z ∈ S.extendedOpenParabolicNbhd ⟨xInf, h⟩ L Tstar,
                    (xInf.time : ℝ) + Tstar ∉ S.survivalTimes z) ∧
                  ∀ xt : Pinf.flow.SpaceTime, (xInf.time : ℝ) + Tstar < xt.time →
                    ∀ R' : ℝ, ENNReal.ofReal R' < L →
                      S.SupTendstoZero (S.sliceBall ⟨xInf, h⟩ R') ((xInf.time : ℝ) + Tstar)
                        (fun z => Pinf.flow.regularPartHeatKernel xt z.val)) := by
  intro sources domains P src C hcompact xInf htInf hx
  obtain ⟨tm, hsub, hI, hIn, hc, hS, hSR, hxsm, hr, Tstar, hTs, hTL, hs, hu, hRm, hd⟩ :=
    original_support_extended_parabolic_limit Q hi hreg hleft hf hK A Tm δ hδ
      hT pole x t hslab hwait hτ hpast hN hmem hrlimit hL
      Pinf hfull hiInf hleftInf hHInf hTInf hsingle C hcompact xInf htInf hx
  refine ⟨tm, hsub, ?_⟩
  intro C'
  let PR := fun o => (P o).restrict
    (inter_subset_left : domains o ∩ Iio T ⊆ domains o)
  let CR := MetricFlowPair.restrictIndexedCorrespondence P C' (Iio T)
  let x0 : (PR none).flow.SpaceTime :=
    ⟨⟨xInf.time, ⟨Pinf.subset xInf.time.2, htInf⟩, xInf.time.2⟩, xInf.point⟩
  have hOI : ∀ o, (P o).times.OrdConnected := hS.ordConnected_times
  have hOIn : ∀ o, (P o).times.Nontrivial := fun o => hS.nontrivial_times o ⟨T, tm o⟩
  have hOC : RegularPartsCompatible P := hS.regularPartsCompatible'
  have hlF : ∀ s ∈ Pinf.times, ∃ q ∈ Pinf.times, q < s := by
    intro s hs'
    obtain ⟨q, hq, hqs⟩ := hleftInf s (Pinf.subset hs')
    exact ⟨q, hfull hq, hqs⟩
  have ho : IsOpen (Subtype.val ⁻¹' (PR none).times : Set Pinf.times) := by
    have he : (Subtype.val ⁻¹' (PR none).times : Set Pinf.times) =
        {t : Pinf.times | (t : ℝ) < T} := by
      ext t
      exact ⟨fun h => h.1.2, fun h => ⟨⟨Pinf.subset t.2, h⟩, t.2⟩⟩
    exact he.symm ▸ isOpen_lt continuous_subtype_val continuous_const
  have hl : ∀ t : (PR none).times, IsLeftAccumulationTime (PR none).times t := by
    intro t
    apply isLeftAccumulationTime_of_ordConnected (hI none) t
    obtain ⟨q, hq, hqt⟩ := hlF t t.2.2
    exact ⟨⟨q, ⟨⟨Pinf.subset hq, hqt.trans t.2.1.2⟩, hq⟩⟩, hqt⟩
  let SC := regularSpacetime hI hIn hc none
  let SO := Pinf.flow.regularPartSpacetime (hOI none) (hOIn none) (hOC none)
  let e := restrictRegularPartHomeomorph (F := Pinf.flow)
    (inter_subset_right : (PR none).times ⊆ Pinf.times) (hI none) ho hl
  have hX : xInf ∈ Pinf.flow.regularPart :=
    (isRegularPoint_restrict_iff inter_subset_right (hI none) ho hl x0).mp hr
  have hlift (yJ : (PR none).flow.regularPart)
      (hyJ : IsSmoothAt CR ∅ hI hIn hc yJ.val) :
      IsSmoothAt C' {T} hOI hOIn hOC (e yJ).val.val := by
    have hcut' : IsSmoothAt CR ({T} ∩ Iio T) hI hIn hc yJ.val := by
      have he : ({T} : Set ℝ) ∩ Iio T = ∅ := by ext t; simp
      exact he.symm ▸ hyJ
    exact (isSmoothAt_restrictOpenPast_iff hS hI hIn hc yJ.val
      ⟨T, hTInf.1, yJ.val.time.2.1.2⟩).mp hcut'
  have hxsmO : IsSmoothAt C' {T} hOI hOIn hOC xInf := hlift ⟨x0, hr⟩ hxsm
  have hw : ∀ t ∈ Pinf.times, ENNReal.ofReal ((x0.time : ℝ) - t) < L ^ (2 : ℕ) →
      t < (x0.time : ℝ) + Tstar → t ∈ (PR none).times := by
    intro t ht _ hp
    have htop : t < T := by
      change t < (xInf.time : ℝ) + Tstar at hp
      linarith [hTs.2]
    exact ⟨⟨Pinf.subset ht, htop⟩, ht⟩
  have himage : (fun z => (e z).val) '' SC.extendedOpenParabolicNbhd ⟨x0, hr⟩ L Tstar =
      SO.extendedOpenParabolicNbhd ⟨xInf, hX⟩ L Tstar :=
    extendedOpenParabolicNbhd_restrictRegularPart_image_of_window inter_subset_right
      (hI none) ho hl (hOI none) (hOIn none) (hIn none) (hOC none) (hc none)
      ⟨x0, hr⟩ L Tstar hw
  have hUO : SO.IsExtendedOpenUnscathed ⟨xInf, hX⟩ L Tstar :=
    (isExtendedOpenUnscathed_restrictRegularPart_iff inter_subset_right
      (hI none) ho hl (hOI none) (hOIn none) (hIn none) (hOC none) (hc none)
      ⟨x0, hr⟩ L Tstar hw).mp hu
  have hRO : SO.RmBoundedOn ((fun z => (e z).val) ''
      SC.extendedOpenParabolicNbhd ⟨x0, hr⟩ L Tstar) ((L ^ (2 : ℕ))⁻¹).toReal :=
    (rmBoundedOn_restrictRegularPart_iff inter_subset_right
      (hI none) ho hl (hOI none) (hOIn none) (hIn none) (hOC none) (hc none) _ _).mp hRm
  refine ⟨hOI, hOIn, hOC, hS, hxsmO, hX, Tstar, hTs, hTL, ?_⟩
  refine ⟨?_, hUO, himage ▸ hRO, ?_⟩
  · rintro z ⟨y, hy, rfl⟩
    obtain ⟨yJ, hyJ, hey⟩ := himage.symm ▸ hy
    exact (congrArg Subtype.val hey) ▸ hlift yJ (hs ⟨yJ, hyJ, rfl⟩)
  · intro hstrict hend
    refine ⟨?_, ?_⟩
    · intro z hz hsurv
      obtain ⟨zJ, hzJ, hez⟩ := himage.symm ▸ hz
      have heI : (xInf.time : ℝ) + Tstar ∈ Iinf := by
        apply hiInf.out (Pinf.subset xInf.time.2) hTInf.1
        exact ⟨by linarith [hTs.1], hend.le⟩
      have heJ : (xInf.time : ℝ) + Tstar ∈ (PR none).times :=
        ⟨⟨heI, hend⟩, hfull heI⟩
      have hsurv' : (xInf.time : ℝ) + Tstar ∈ SO.survivalTimes z := hsurv
      have hso : (xInf.time : ℝ) + Tstar ∈ SO.survivalTimes (e zJ).val :=
        (congrArg (fun w : Pinf.flow.regularPart =>
          (xInf.time : ℝ) + Tstar ∈ SO.survivalTimes w) hez).mpr hsurv'
      have hcut : (xInf.time : ℝ) + Tstar ∈ SC.survivalTimes zJ :=
        (survivalTimes_restrictRegularPart inter_subset_right (hI none) ho hl
          (hOI none) (hOIn none) (hIn none) (hOC none) (hc none) zJ).symm ▸
            ⟨hso, heJ⟩
      exact (hd hstrict hend).1 zJ hzJ hcut
    · intro xt hxt R' hR'
      have hv := isChartDensityBefore_originalHeatKernel_restrictFlowTime
        (hOI none) hlF (inter_subset_right : (PR none).times ⊆ Pinf.times) ho hl xt
      have hk := ((hd hstrict hend).2 R' hR').2.2 xt.time hxt _ _ hv
      have hnear : ∃ η > 0,
          Ioo ((xInf.time : ℝ) + Tstar - η) ((xInf.time : ℝ) + Tstar) ∩ Pinf.times ⊆
            (PR none).times := by
        refine ⟨1, zero_lt_one, ?_⟩
        rintro t ⟨ht, hti⟩
        exact ⟨⟨Pinf.subset hti, ht.2.trans hend⟩, hti⟩
      exact (supTendstoZero_sliceBall_restrictRegularPart_iff inter_subset_right
        (hI none) ho hl (hOI none) (hOIn none) (hIn none) (hOC none) (hc none)
        ⟨x0, hr⟩ R' ((xInf.time : ℝ) + Tstar)
        (fun z => Pinf.flow.regularPartHeatKernel xt z.val) hnear).mp hk

end Bamler.SmoothFlow
