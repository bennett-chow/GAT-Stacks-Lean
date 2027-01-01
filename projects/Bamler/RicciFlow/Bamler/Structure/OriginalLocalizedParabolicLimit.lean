/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalFullRegularParabolicLimit
import RicciFlow.Bamler.MetricFlow.PairWaitingPointLocalization
import RicciFlow.Bamler.MetricFlow.TerminalSupportPoint
import RicciFlow.Bamler.MetricFlow.SupportParabolicNeighborhood
/-! # Original regular parabolic limits from constructed localization
Actual compact pair convergence and an admitted entropy anchor produce the source
slab, finite Pstar localization and positive waiting margin. Strict-past source
points remain explicit in this step; arbitrary early time admission is separate.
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
/-- Original compact convergence and an admitted positive-age entropy anchor construct
one full regular neighborhood, with original geometric and all later-pole kernel conclusions.
The local source slab, waiting margin and Pstar localization are derived. -/
theorem original_localized_regular_parabolic_limit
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
    {T τ₀ Y : ℝ} (hτ₀ : 0 < τ₀)
    (hT : ∀ k, IsGreatest (D k).carrier T) (pole x : ∀ k, M k)
    (t : ∀ k, ↥((D k).carrier ∩ Iio T))
    (hanchor : ∀ᶠ k in atTop, T - τ₀ ∈ (D k).carrier)
    (hN : ∀ᶠ k in atTop,
      -Y ≤ pointedNashEntropy (Q k).base.metric (K k) (T - τ₀) T (pole k))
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
  have top : ∀ o, IsGreatest (P o).times T := by
    intro o
    cases o with
    | none => exact ⟨hfull hTInf.1, fun _ hs => hTInf.2 (Pinf.subset hs)⟩
    | some k => exact hT k
  have hsub : ∀ o, Subsingleton ((P o).flow.Slice ⟨T, (top o).1⟩) := by
    intro o
    cases o with
    | none => exact hsingle.choose_spec
    | some k =>
      exact
        (MetricFlowPair.hasSingletonSlice_ofConjugateHeatFlowSupport_conjugateHeatKernelOfGreatest
        (F := metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)) (hT k) (pole k)).choose_spec
  let terminal : ∀ o, (P o).flow.Slice ⟨T, (top o).1⟩ :=
    fun o => Classical.choice ((P o).nonempty_slice ⟨T, (top o).1⟩)
  have hOI : ∀ o, (P o).times.OrdConnected := by
    intro o
    cases o with
    | none => exact (Subset.antisymm Pinf.subset hfull).symm ▸ hiInf
    | some k => exact hi k
  have hl : ∀ s ∈ Pinf.times, ∃ q ∈ Pinf.times, q < s := by
    intro s hs
    obtain ⟨q, hq, hqs⟩ := hleftInf s (Pinf.subset hs)
    exact ⟨q, hfull hq, hqs⟩
  obtain ⟨a, A, Tm, δ, _hA, hδ, _ha, hwait, hτ, hpast, hslab, hmem⟩ :=
    hcompact.exists_waiting_parabolic_localization (fun _ => subset_rfl)
      hOI hl hHInf top hsub hτ₀ hanchor terminal (extend (P := P) xInf src) hx htInf
  have hpole (k : ℕ) : (terminal (some k)).val = pole k :=
    MetricFlowPair.ofConjugateHeatFlowSupport_terminal_val
      (F := metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)) (hT k) (pole k)
      (terminal (some k))
  have hmemFull : ∀ᶠ k in atTop, ∃ hb : T - Tm ∈ (D k).carrier,
      (⟨⟨t k, (t k).2.1⟩, x k⟩ : (metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).SpaceTime) ∈
        (metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).parabolicNeighborhood
          ⟨⟨T, (hT k).1⟩, pole k⟩ A Tm 0 hb := by
    filter_upwards [hmem] with k hk
    obtain ⟨hb, hk⟩ := hk
    have h := (MetricFlowPair.mem_parabolicNeighborhood_ofConjugateHeatFlowSupport_iff
      ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
        (hT k) (pole k)) ⟨⟨T, (top (some k)).1⟩, terminal (some k)⟩ (src k)
        A Tm 0 hb).mp hk
    change (⟨⟨t k, (t k).2.1⟩, x k⟩ :
        (metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).SpaceTime) ∈
      (metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).parabolicNeighborhood
        ⟨⟨T, (hT k).1⟩, (terminal (some k)).val⟩ A Tm 0 hb at h
    rw [hpole k] at h
    exact ⟨hb, h⟩
  exact original_full_regular_parabolic_limit Q hi hreg hleft hf hK A Tm δ hδ
    hT pole x t hslab hwait hτ hpast hN hmemFull hrlimit hL
    Pinf hfull hiInf hleftInf hHInf hTInf hsingle C hcompact xInf htInf hx
end Bamler.SmoothFlow
