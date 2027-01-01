/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.MetricSpace.ENNRealLipschitzGlobalization
import RicciFlow.Bamler.MetricFlow.RegularChartMeasure
import RicciFlow.Bamler.MetricFlow.Intrinsic
import RicciFlow.Bamler.MetricFlow.OriginalConvergenceChartSpatialRadius
import RicciFlow.Bamler.MetricFlow.RicciFlowConcentration
import RicciFlow.Bamler.Structure.IntrinsicLimit
/-! # Global ambient-slice comparison for the selected original radius

Actual regular-chart local isometries turn the intrinsic P11 comparison into
an ambient local estimate. Length-space globalization handles zero boundary
values and infinity. The original-family theorem derives intrinsicness from
actual source geometry and the future-continuous limit, retaining the selected
atlas, its inherited locus, and the same given radius function.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology DifferentialGeometry
open scoped ENNReal
universe u
namespace Bamler.MetricFlow
private theorem local_radius_comparison
    {I : Set ℝ} {F : MetricFlow.{u} I} (t : I)
    (hacc : IsLeftAccumulationTime I t) (r : F.Slice t → ℝ≥0∞)
    (φ : F.RegularChart) (ht : (t : ℝ) ∈ φ.times) (p : φ.Carrier)
    (hcomp : ∀ a b : φ.Carrier,
      r (φ.slice ⟨t, ht⟩ a) ≤ r (φ.slice ⟨t, ht⟩ b) +
        riemannianEDistOf (φ.metric t) a b) :
    ∀ᶠ y in 𝓝 (φ.slice ⟨t, ht⟩ p),
      r (φ.slice ⟨t, ht⟩ p) ≤ r y + edist (φ.slice ⟨t, ht⟩ p) y := by
  obtain ⟨U, hU, hiso⟩ := φ.localIsometry ⟨t, ht⟩ p
  have hp : p ∈ interior U := mem_interior_iff_mem_nhds.mpr hU
  have hopen := φ.isOpenMap_slice ht hacc (interior U) isOpen_interior
  filter_upwards [hopen.mem_nhds (mem_image_of_mem (φ.slice ⟨t, ht⟩) hp)] with y hy
  obtain ⟨q, hq, rfl⟩ := hy
  rw [hiso p (interior_subset hp) q (interior_subset hq)]
  exact hcomp p q

/-- Intrinsic comparisons on actual regular charts globalize in the original
slice metric. Only nonzero values need chart coverage; zero boundary values
are handled by nonnegativity and continuity in the length-space argument. -/
theorem ennreal_le_add_edist_of_regularCharts
    {I : Set ℝ} (F : MetricFlow.{u} I) (t : I)
    (hacc : IsLeftAccumulationTime I t)
    (hint : F.IsIntrinsicAt t) (r : F.Slice t → ℝ≥0∞) (hr : Continuous r)
    (hchart : ∀ x : F.Slice t, r x ≠ 0 →
      ∃ (φ : F.RegularChart) (ht : (t : ℝ) ∈ φ.times) (p : φ.Carrier),
        φ.slice ⟨t, ht⟩ p = x ∧
        ∀ a b : φ.Carrier,
          r (φ.slice ⟨t, ht⟩ a) ≤ r (φ.slice ⟨t, ht⟩ b) +
            riemannianEDistOf (φ.metric t) a b) :
    ∀ x y : F.Slice t, r x ≤ r y + edist x y := by
  apply hint.ennreal_le_add_edist_of_locally_le hr
  intro x hx
  obtain ⟨φ, ht, p, hp, hcomp⟩ := hchart x hx.ne'
  rw [← hp]
  exact local_radius_comparison t hacc r φ ht p hcomp

end Bamler.MetricFlow

open Set Filter Topology MeasureTheory DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff ENNReal NNReal
universe v w
namespace Bamler.SmoothFlow
open MetricFlow.SmoothConvergence
private local instance {n : ℕ} [NeZero n] : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

/-- The already chosen original-radius limit globalizes in the actual slice metric.
The selected convergence atlas and its genuine source limits are retained; original
source geometry and the future-continuous singleton-terminal limit supply intrinsicness. -/
theorem original_radius_slice_le_add_edist_of_chart_limits
    {n : ℕ} [NeZero n] {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {T : ℝ} (hT : ∀ k, IsGreatest (D k).carrier T) (pole : ∀ k, M k)
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf)
    (hTInf : IsGreatest Iinf T) (hsingle : Pinf.HasSingletonSlice T)
    (hfuture : Pinf.flow.IsFutureContinuous) :
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier := fun k =>
      MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
          (hT k) (pole k))
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    ∀ {A J : Set ℝ} (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
      (_ : Setting P C J (bamlerHn n))
      (U : Set Pinf.flow.SpaceTime)
      {ι : Type w} (Q : ι → ConvergenceChart P C J)
      (_ : (⋃ a, range (Q a).lim.toSpaceTime) =
        U ∩ {z | (z.time : ℝ) < T})
      (_ : ∀ a, IsOpen (Q a).lim.times)
      (N : ι → ℕ)
      (hadm : ∀ a k, N a ≤ k → interior (Q a).lim.times ⊆ ((Q a).chart k).openTimes),
        let F : ∀ a, ℕ → (↥(interior (Q a).lim.times ∩ Iio T) ×
            (Q a).lim.Carrier) → ℝ≥0∞ :=
          fun a k z => if hk : N a ≤ k then
            curvatureRadius (S k)
              (((Q a).chart k).slice ⟨z.1, (hadm a k hk z.1.2.1).1⟩
                ((Q a).toCarrier k z.2)).val z.1
            else 0
        ∀ R : Pinf.flow.SpaceTime → ℝ≥0∞,
          (∀ a z, Tendsto (fun k => F a k z) atTop
            (𝓝 (R ((Q a).lim.toSpaceTime (z.2, ⟨z.1, interior_subset z.1.2.1⟩))))) →
          ∀ (t : Pinf.times), (t : ℝ) < T →
            Continuous (fun x : Pinf.flow.Slice t => R (⟨t, x⟩ : Pinf.flow.SpaceTime)) →
            (∀ x : Pinf.flow.Slice t,
              (⟨t, x⟩ : Pinf.flow.SpaceTime) ∉ U →
                R (⟨t, x⟩ : Pinf.flow.SpaceTime) = 0) →
            ∀ x y : Pinf.flow.Slice t,
              R (⟨t, x⟩ : Pinf.flow.SpaceTime) ≤
                R (⟨t, y⟩ : Pinf.flow.SpaceTime) + edist x y := by
  classical
  intro sources domains P A J C hS U ι Q hcover hopen N hadm F R hlim
    t ht hcont hzero
  have hTmem : T ∈ Pinf.times := hS.fullyDefined none hTInf.1
  let tT : Pinf.times := ⟨T, hTmem⟩
  let _ : Subsingleton (Pinf.flow.Slice tT) := hsingle.choose_spec
  have hgreatest : ∀ s : Pinf.times, s ≤ tT := fun s => hTInf.2 (Pinf.subset s.2)
  have hsource (k : ℕ) : (sources k).flow.IsIntrinsic :=
    isIntrinsic_superRicciFlowHeatKernelPair (hi k) _ _ _ (hT k) (pole k)
  have hint : Pinf.flow.IsIntrinsic :=
    RicciFlow.Bamler.Structure.limit_isIntrinsic_of_futureContinuous hS.converges
      (hS.ordConnected none) (hS.ordConnected_times none) hS.hConcentrated
      (fun k => (hsource k).isAlmostAlwaysIntrinsic) hfuture tT hgreatest
  have hleft : ∀ s ∈ Pinf.times, ∃ q ∈ Pinf.times, q < s := by
    intro s hs
    obtain ⟨q, hq, hqs⟩ := hS.leftOpen none s (Pinf.subset hs)
    exact ⟨q, hS.fullyDefined none hq, hqs⟩
  have hacc : MetricFlow.IsLeftAccumulationTime Pinf.times t :=
    MetricFlow.isLeftAccumulationTime_of_leftOpen (hS.ordConnected_times none) hleft t.2
  apply MetricFlow.ennreal_le_add_edist_of_regularCharts Pinf.flow t hacc (hint t)
    (fun x => R (⟨t, x⟩ : Pinf.flow.SpaceTime)) hcont
  intro x hx
  have hxSmooth : (⟨t, x⟩ : Pinf.flow.SpaceTime) ∈ U := by
    by_contra hnot
    exact hx (hzero x hnot)
  have hxCover : (⟨t, x⟩ : Pinf.flow.SpaceTime) ∈ ⋃ a, range (Q a).lim.toSpaceTime := by
    rw [hcover]
    exact ⟨hxSmooth, ht⟩
  obtain ⟨a, ⟨p, s⟩, hps⟩ := mem_iUnion.mp hxCover
  have hst : (s : ℝ) = (t : ℝ) :=
    congrArg (fun z : Pinf.flow.SpaceTime => (z.time : ℝ)) hps
  have htChart : (t : ℝ) ∈ (Q a).lim.times := hst ▸ s.2
  have hp : (Q a).lim.slice ⟨t, htChart⟩ p = x :=
    ((Q a).lim.eq_slice_of_toSpaceTime_eq (t := ⟨t, htChart⟩) hps).2
  refine ⟨(Q a).lim, htChart, p, hp, ?_⟩
  intro x y
  have hti : (t : ℝ) ∈ interior (Q a).lim.times := by
    rwa [(hopen a).interior_eq]
  let tt : ↥(interior (Q a).lim.times ∩ Iio T) := ⟨t, hti, ht⟩
  have hcomp := (original_convergence_chart_radius_limit_spatial S hi hf hK hT pole
    Pinf C (Q a) (N a) (hadm a)
    (fun z => R ((Q a).lim.toSpaceTime (z.2, ⟨z.1, interior_subset z.1.2.1⟩)))
    (hlim a)).1 tt x y
  exact hcomp

end Bamler.SmoothFlow
