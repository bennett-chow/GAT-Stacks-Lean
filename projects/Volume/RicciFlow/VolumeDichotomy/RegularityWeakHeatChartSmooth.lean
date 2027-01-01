/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatChartRepresentative
import RicciFlow.VolumeDichotomy.RegularityCompactCoordinateSmooth

/-! # From smooth local almost-everywhere representatives to the literal compact test -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.PDE.RicciFlow.Soliton ProbabilityTheory
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Interior regularity in the usual almost-everywhere sense, expressed on
a neighborhood in the chart centered at each point of the physical slab. -/
def HasLocalSmoothHeatRepresentatives [MeasurableSpace E] (ν : Measure E) (J : Set ℝ)
    (u : ℝ → M → ℝ) : Prop :=
  ∀ t ∈ J, ∀ x : M, let e := extChartAt 𝓘(ℝ, E) x
      ∃ (T : Set ℝ) (Ω : Set E) (w : ℝ × E → ℝ),
        IsOpen T ∧ t ∈ T ∧ T ⊆ J ∧ IsOpen Ω ∧ e x ∈ Ω ∧ Ω ⊆ e.target ∧
        ContDiffOn ℝ (⊤ : ℕ∞) w (T ×ˢ Ω) ∧
        (fun z : ℝ × E => u z.1 (e.symm z.2)) =ᵐ[(volume.restrict T).prod (ν.restrict Ω)] w

omit [FiniteDimensional ℝ E] in
/-- Smooth almost-everywhere representatives may be chosen independently at
each point in its own chart. Separate continuity identifies the literal
coordinate, so the genuinely smooth function on the full slab is u itself. -/
theorem contMDiffOn_of_local_ae_heat_representatives
    [MeasurableSpace E] (ν : Measure E) [ν.IsOpenPosMeasure] [SFinite ν]
    {J : Set ℝ} (u : ℝ → M → ℝ) (hu : ∀ t ∈ J, Continuous (u t))
    (ht : ∀ x, ContinuousOn (fun t => u t x) J)
    (hlocal : HasLocalSmoothHeatRepresentatives ν J u) :
    ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry u) (J ×ˢ univ) := by
  rintro ⟨t,x⟩ ⟨htJ,_⟩
  let e := extChartAt 𝓘(ℝ, E) x
  obtain ⟨T,Ω,w,hT,htT,hTJ,hΩ,hxΩ,hΩe,hw,he⟩ := hlocal t htJ x
  let f := fun s z => u s (e.symm z)
  have hf := contDiffOn_of_ae_chart_heat_representative ν hT hΩ f
    (fun s hs => (hu s (hTJ hs)).comp_continuousOn ((continuousOn_extChartAt_symm x).mono hΩe))
    (fun z _ => (ht (e.symm z)).mono hTJ) hw he
  let j := fun p : ℝ × M => (p.1,e p.2)
  have hj : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ × E) ∞ j (t,x) :=
    contMDiffAt_fst.prodMk_space ((contMDiffAt_extChartAt' (I := 𝓘(ℝ, E))
      (mem_chart_source E x)).comp (t,x) contMDiffAt_snd)
  have hf' : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ) ∞ (uncurry f) (t,e x) :=
    (hf.contDiffAt ((hT.prod hΩ).mem_nhds (show (t,e x) ∈ T ×ˢ Ω from ⟨htT,hxΩ⟩))).contMDiffAt
  apply ContMDiffAt.contMDiffWithinAt
  apply (hf'.comp (t,x) hj).congr_of_eventuallyEq
  have hx : e.source ∈ 𝓝 x := by
    simpa only [e,extChartAt_source] using (chartAt E x).open_source.mem_nhds (mem_chart_source E x)
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hx] with z hz
  change u z.1 z.2 = u z.1 (e.symm (e z.2))
  rw [e.left_inv hz]

end RicciFlow.VolumeDichotomy
