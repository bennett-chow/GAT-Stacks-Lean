/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowVanishingEnergy
import RicciFlow.VolumeDichotomy.ClosedTangentPhysicalSolitonError
import RicciFlow.VolumeDichotomy.ClosedTangentSelfsimilarScales
import RicciFlow.Bamler.Entropy.PointedSolitonDefect

/-! # Vanishing of the actual tangent soliton defect on a prescribed regular chart -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Bamler.Entropy RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- For the literal selected unit-scale almost-selfsimilar closed rows, every
continuous chart limit of the squared soliton defects vanishes on each open
strict-past band. The original kernel supplies both the energy and density.
The chart-limit identification is left as an explicit convergence hypothesis. -/
theorem original_tangent_chart_soliton_defect_zero {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (W : Opens K.lim.Carrier) [Nonempty W] [SigmaCompactSpace W]
    (τ : ℕ → ℕ) (hτ : StrictMono τ) {l r : ℝ} (hlr : l < r) (hr : r < 0)
    {J : Set ℝ} (hJ : IsOpen J) (hband : J ⊆ Icc l r) (ht : J ⊆ K.lim.times)
    (v : ℝ → W → ℝ) (hv : ContinuousOn (uncurry v) (J ×ˢ univ)) :
    let H i := heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
      (P.ricciFlow i).locallySmooth
    let A i t x := kernelSolitonDefectSq (P.metric i) (H i) t 0 (P.pole i) x
    (∀ t ∈ J, ∀ x : W, Tendsto (fun i => pullFun (K.chart (τ i)) (K.toCarrier (τ i))
      (fun z => A (σ (τ i)) z.time z.point.val) (t,x.val)) atTop (𝓝 (v t x))) →
      ∀ t ∈ J, ∀ x : W, v t x = 0 := by
  intro H A hval
  have energy := (P.tangent_rows_soliton_error_on_negative_band hε (l := l) hr hgood).1
  have late := (hσ.comp hτ).tendsto_atTop
  apply P.original_window_defect_eq_zero hb htimes σ hσ K W τ hτ hr hJ hband ht
    (fun i => A (σ (τ i))) (fun _ _ _ => kernelSolitonDefectSq_nonneg _ _ _ _ _ _) _
    v hv hval (energy.comp late)
  have depth : Tendsto (fun n => (P.depth n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P.depth_tendsto
  filter_upwards [late.eventually (depth.eventually (eventually_gt_atTop (-l)))] with i hi
  let n := σ (τ i)
  have hn : -l < (P.depth n : ℝ) := hi
  let q := -((P.depth n : ℝ) + 1)
  have hq : q < l := by dsimp only [q]; linarith
  have hq₀ := hq.trans (hlr.trans hr)
  let S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) (closedPoleSlab (P.depth n) 0 le_rfl) :=
    { base.metric := P.metric n }
  have hS : IsSolutionOn S := isSolutionOn_closed_of_isRicciFlowOn hq₀ (P.ricciFlow n)
  have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (P.metric n)
    ordConnected_Icc (P.ricciFlow n).locallySmooth q (left_mem_Icc.mpr hq₀.le) 0
    (right_mem_Icc.mpr hq₀.le) hq₀.le
  exact kernelSolitonDefectSq_continuousOn S hS hK ((P.ricciFlow n).locallySmooth q
    (left_mem_Icc.mpr hq₀.le) 0 (right_mem_Icc.mpr hq₀.le) hq₀.le)
    hq.le hlr hr le_rfl (Icc_subset_Icc hq.le hr.le) (P.pole n)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
