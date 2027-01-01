/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorFlatPotential
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartLogDensity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartPotentialConvergence
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CompactGraphImage
import RicciFlow.Bamler.MetricFlow.ConvergenceChartConjugateShift

/-! # Uniform convergence of the genuine physical log-density graphs on regular cores -/
noncomputable section
open Set Filter Topology MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.PDE.RicciFlow.Entropy RicciFlow.Analysis.Entropy
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.SmoothKernel
open scoped ContDiff Manifold Topology ENNReal NNReal
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact nonzero
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {G : MetricFlow.{u} (Iic (0 : ℝ))} {ν : G.ConjugateHeatFlow}
  {E : InteriorTangentSequence B t (ofConjugateHeatFlowSupport ν)}
  {p : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}

/-- The original compact flow's row potential in the coordinates of an
interior-tangent convergence chart. The standard zero extension only affects
times outside the stage chart. -/
def ZoomAtlas.physicalChartPotential (A : E.ZoomAtlas p) (i : A.chartIndex) (n : ℕ) :
    ℝ × (A.chart i).lim.Carrier → ℝ :=
  let j := A.index n
  pullFun ((A.chart i).chart n) ((A.chart i).toCarrier n) (fun z =>
    kernelPotential (E.slabSolution j).base.metric (E.zoomKernel j) z.time 0 (E.point j).val
      z.point.val)

/-- Smooth convergence of the actual closed source's original fundamental
kernel potentials with their canonical normalization, on the regular chart. -/
theorem ZoomAtlas.physicalChartPotential_tendsto (A : E.ZoomAtlas p) (i : A.chartIndex) :
    CInfLocConvergesOn (n := (A.chart i).lim.dim) {z | z.1 ∈ interior (A.chart i).lim.times}
      (A.physicalChartPotential i) (fun z => A.potential i z.1 z.2) := by
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (R.time 0) (R.pole 0)
  let K := A.chart i
  let U := {z : ℝ × K.lim.Carrier | z.1 ∈ interior K.lim.times}
  have ho : IsOpen U := isOpen_interior.preimage continuous_fst
  let : LocallyCompactSpace K.lim.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin K.lim.dim)) K.lim.Carrier
  have hl := (K.log_nonterminalDensity_tendsto A.setting).const_sub
    (fun z => -(2 * Real.log (4 * Real.pi * (0-z.1))))
  apply CInfLocConvergesOn.congr_eventually ho hl
  · intro L hL _
    refine ⟨U,ho,hL,?_⟩
    filter_upwards [K.eventually_embedding] with n hn
    intro z hz
    have hst : z.1 ∈ (K.chart n).times := hn.1 (interior_subset hz)
    have ht₀ : z.1 < 0 := by
      have hs : z.1 ∈ interior (Iic (0:ℝ)) := interior_mono K.lim.times_subset hz
      simpa only [interior_Iic,mem_Iio] using hs
    let j := A.index n
    let φ := K.chart n
    have hleft (r : ℝ) (hr : r ∈ E.window j) : ∃ v ∈ E.window j, v < r := by
      obtain ⟨v,hv,hvr⟩ := exists_between hr.1
      exact ⟨v,⟨hv,hvr.le.trans hr.2⟩,hvr⟩
    have he := nonterminalDensity_compact_heatSupport ordConnected_Ioc hleft
      (E.slab_ricci j) (E.slab_kernel j) (E.greatest j) (E.point j).val
      (φ.times_subset hst) ht₀ (φ.slice ⟨z.1,hst⟩ (K.toCarrier n z.2))
    simp only [physicalChartPotential, SmoothConvergence.pullFun,dite_eq_left hst,K]
    change -Real.log _ - ((Module.finrank ℝ (Euc 4) : ℝ) / 2) * _ = -_ - Real.log _
    rw [show ((Module.finrank ℝ (Euc 4) : ℝ) / 2) = 2 by norm_num [Euc]]
    exact (congrArg (fun a : ℝ => -Real.log a - 2 * Real.log (4*Real.pi*(0-z.1)))
      he.symm).trans ((show ∀ a b : ℝ, -a-b = -b-a from fun _ _ => by ring) _ _)
  · intro z hz
    have hs : z.1 < 0 := by
      have hs : z.1 ∈ interior (Iic (0:ℝ)) := interior_mono K.lim.times_subset hz
      simpa only [interior_Iic,mem_Iio] using hs
    have hd := A.chart_dim i ⟨z.1,interior_subset hz⟩ hs z.2
    have hp (x : K.lim.Carrier) : 0 < pullFun K.lim id
        (nonterminalDensity ordConnected_Iic (ofConjugateHeatFlowSupport ν).conjugate) (z.1,x) :=
      K.lim.pullFun_nonterminalDensity_pos (ofConjugateHeatFlowSupport ν) ordConnected_Iic hz
    let ρ := fun x : K.lim.Carrier => pullFun K.lim id
      (nonterminalDensity ordConnected_Iic (ofConjugateHeatFlowSupport ν).conjugate) (z.1,x)
    have hform := congrFun (perelmanPotential_eq_neg_log (n := K.lim.dim) (neg_pos.mpr hs)
      (u := ρ) hp) z.2
    change perelmanPotential K.lim.dim (-z.1) ρ z.2 =
      -(2 * Real.log (4 * Real.pi * (0-z.1))) - Real.log (ρ z.2)
    rw [hform,show K.lim.dim = 4 from hd,zero_sub]
    push_cast
    ring

/-- Every fixed physical chart core admits uniform convergence of the projected
height graph, at its given time and with any fixed transverse coordinates. -/
theorem ZoomAtlas.tendstoUniformlyOn_compact_graph (A : E.ZoomAtlas p) (i : A.chartIndex)
    {s : ℝ} (hs : s ∈ interior (A.chart i).lim.times)
    {L : Set (A.chart i).lim.Carrier} (hL : IsCompact L) {Y : Type*} [PseudoMetricSpace Y]
    (Z : (A.chart i).lim.Carrier → Y) :
    TendstoUniformlyOn (fun n x => (Z x,A.physicalChartPotential i n (s,x)))
      (fun x => (Z x,A.potential i s x)) atTop L := by
  let K := A.chart i
  let : LocallyCompactSpace K.lim.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin K.lim.dim)) K.lim.Carrier
  have h := (tendstoLocallyUniformlyOn_iff_forall_isCompact
    (isOpen_interior.preimage continuous_fst)).mp (A.physicalChartPotential_tendsto i).1
    ({s} ×ˢ L) (fun z hz => by
      change z.1 ∈ interior (A.chart i).lim.times
      simpa only [mem_singleton_iff.mp hz.1] using hs)
    (isCompact_singleton.prod hL)
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with n hn x hx
  exact (max_lt_iff.mpr ⟨by simpa using hε,hn (s,x) ⟨rfl,hx⟩⟩)

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
