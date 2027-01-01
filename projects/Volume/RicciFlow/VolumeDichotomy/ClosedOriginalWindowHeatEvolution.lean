/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowCompactMass
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowMovingPoleKernel
import RicciFlow.VolumeDichotomy.ClosedLineMovingPoleCompactSeed

/-! # Propagation of signed compact tests to moving poles on the original closed flows -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
/-- The induced Riemannian volume on an arbitrary open part of a regular chart. -/
def regularChartOpenVolume {I : Set ℝ} {F : MetricFlow.{u} I} (φ : F.RegularChart)
    (t : ℝ) (U : Opens φ.Carrier) : @Measure U (borel U) :=
  letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 φ.dim) U.isOpen)
  riemannianVolumeMeasure (𝓡 φ.dim) U ((φ.metric t).restrictOpen U)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- A single comparison tail gives all compact-mass tests on its earlier chart
and computes the heat evolution of any signed compactly supported seed at
every convergent sequence of later poles on the prescribed correspondence. -/
theorem original_window_compact_heat_evolution {a b : ℝ} (hbh : b ≤ h)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅) :
    let R (o : Option ℕ) := restrictFamily P.poleRows (Ioo a b) (o.map σ)
    let C := (restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
      (Option.map σ)
    let H i := heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
      (P.ricciFlow i).locallySmooth
    ∃ o : ℕ, ∀ s (hs : s ∈ interior K.lim.times), ∀ (W : Opens K.lim.Carrier) (w : W),
      let τ : (R none).times := ⟨s, K.lim.times_subset (interior_subset hs)⟩
      let μ := ((R none).conjugate.probability τ : Measure ((R none).flow.Slice τ))
      ∃ c : RegularSliceComparison (K.lim.metric s) w.val (fun i => P.metric i s)
          (P.sliceKernel s) (fun B => μ.real (K.lim.slice ⟨s, interior_subset hs⟩ '' B)),
        c.domain = W ∧ c.seq = (fun i => σ (i + o)) ∧
        (∀ i, ∃ hi : s ∈ (K.chart (i + o)).times, ∀ y : c.domain,
          c.embed i y = ((K.chart (i + o)).slice ⟨s, hi⟩ (K.toCarrier (i + o) y.val)).val) ∧
        ∀ (x : (R none).flow.SpaceTime) (xs : ∀ i, (R (some i)).flow.SpaceTime) (J : Set ℝ),
          C.PointConvergesWithin (fun o => (extend x xs o).time)
            (fun o => (extend x xs o).point) J →
          s < (x.time : ℝ) → ∀ (ψ : ℕ → c.domain → ℝ) (v : c.domain → ℝ) (D : Set c.domain),
          IsCompact D → (∀ᶠ i in atTop, Continuous (ψ i)) → TendstoLocallyUniformly ψ v atTop →
          (∀ᶠ i in atTop, ∀ y ∉ D, ψ i y = 0) →
          Tendsto (fun i => kernelEvolution (P.metric (c.seq i)) (H (c.seq i)) s
            ((c.embed i).extend (ψ i) 0) (xs (i + o)).time (xs (i + o)).point.val) atTop
            (𝓝 (∫ y in D, (R none).flow.regularPartHeatKernel x
              (K.lim.toSpaceTime (y.val, ⟨s, interior_subset hs⟩)) * v y
                ∂regularChartOpenVolume K.lim s c.domain)) := by
  intro R C H
  obtain ⟨o, ho⟩ := P.original_window_compact_mass_on_prescribed_maps hbh htimes σ hσ K
  refine ⟨o, ?_⟩
  intro s hs W w τ μ
  obtain ⟨c, hW, hseq, hem⟩ := ho s hs W w
  refine ⟨c, hW, hseq, hem, ?_⟩
  intro x xs J hx hst ψ v D hD hψ hψv hsupp
  let : SigmaCompactSpace c.domain := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 K.lim.dim) c.domain.isOpen)
  obtain ⟨b', hsb, hbx⟩ := exists_between hst
  have hk := (P.original_window_actual_kernel_smooth_before_moving_pole hbh htimes σ hσ K
    x xs J hx b' hbx).1
  have hlocal := tendstoLocallyUniformlyOn_univ.mp (hk.comp (fun y : c.domain => (s, y.val))
    (fun _ _ => ⟨hs, hsb⟩) (continuous_const.prodMk continuous_subtype_val).continuousOn)
  let T (i : ℕ) := ((xs (i + o)).time : ℝ)
  let z (i : ℕ) := (xs (i + o)).point.val
  let σ' (i : ℕ) := i + o
  have hσ' : StrictMono σ' := fun _ _ h => Nat.add_lt_add_right h o
  have ht := (C.pointConvergesWithin_iff _ _ _).mp hx
  have hlate : ∀ᶠ i in atTop, s < T i :=
    hσ'.tendsto_atTop.eventually (ht.1.eventually (Ioi_mem_nhds hst))
  apply closedLine_moving_pole_compact_seed (fun i => P.metric (c.seq i))
    (fun i => H (c.seq i)) s T z hlate c.embed c.localDiffeo c.injective _
    c.metric ψ v _ hψ hψv _ _ hD hsupp
  · filter_upwards [hlate] with i hi
    obtain ⟨htime, _⟩ := hem i
    have hsrow : s ∈ (closedPoleSlab (P.depth (c.seq i)) h hh).carrier := by
      rw [hseq]
      exact ((K.chart (i + o)).times_subset htime).2
    have htrow : T i ∈ (closedPoleSlab (P.depth (c.seq i)) h hh).carrier := by
      rw [hseq]
      exact (xs (i + o)).time.2.2
    have hevo := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth
      (P.metric (c.seq i)) ordConnected_Icc (P.ricciFlow (c.seq i)).locallySmooth
      s hsrow (T i) htrow hi.le
    exact ((hevo.smooth.contMDiff_spatial le_rfl hi le_rfl).continuous.comp
      (continuous_const.prodMk (c.localDiffeo i).contMDiff.continuous))
  · intro U hU y
    obtain ⟨B, hB, he⟩ := hlocal U hU y
    refine ⟨B, hB, ?_⟩
    filter_upwards [hσ'.tendsto_atTop.eventually he] with i hi y' hy
    obtain ⟨htime, hemb⟩ := hem i
    simpa only [Function.comp_apply, SmoothConvergence.pullFun, dite_eq_left htime,
      dite_eq_left (interior_subset hs), id_eq, RegularChart.toSpaceTime_point,
      RegularChart.toSpaceTime_time, σ', T, z, H, hseq, hemb] using hi y' hy

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
