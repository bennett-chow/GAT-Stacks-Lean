/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorZoomCoordinates
import RicciFlow.Geometry.Flow.RicciFlow.ParabolicScaling
import RicciFlow.Analysis.Heat.Evolving.IntervalKernelScaling

/-! # Growing closed-past Ricci slabs for the measured infinitesimal tangent -/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact nonzero
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (E : InteriorTangentSequence B t Q)

/-- Past time depth after centering at the inner marked pole and applying its true dilation. -/
def depth (i : ℕ) : ℝ := (((E.index i : ℝ)+1)+t)*(E.scale i : ℝ)^2

theorem depth_pos (i : ℕ) : 0 < E.depth i := by
  have h := (E.time_mem i).1
  change -((E.index i : ℝ)+1) < t at h
  exact mul_pos (by linarith) (sq_pos_of_pos (E.scale_pos i))

abbrev window (i : ℕ) : Set ℝ := Ioc (-E.depth i) 0

theorem pretime_mem (i : ℕ) {s : ℝ} (hs : s ∈ E.window i) :
    t+s/(E.scale i : ℝ)^2 ∈ physicalWindow (E.index i) := by
  have hc := sq_pos_of_pos (E.scale_pos i)
  have h := hs.1
  change -((((E.index i : ℝ)+1)+t)*(E.scale i : ℝ)^2) < s at h
  refine ⟨?_, (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs.2 hc.le)).trans
    (E.time_mem i).2⟩
  change -((E.index i : ℝ)+1) < _
  have hl : -(((E.index i : ℝ)+1)+t) < s/(E.scale i : ℝ)^2 :=
    (lt_div_iff₀ hc).mpr (by rwa [neg_mul])
  linarith

theorem eventually_subset_window (a b : ℝ) (h : Icc a b ⊆ Iic (0 : ℝ)) :
    ∀ᶠ i in atTop, Icc a b ⊆ E.window i := by
  have hi := (tendsto_natCast_atTop_atTop (R := ℝ)).comp E.strictMono.tendsto_atTop
  have hs : Tendsto (fun i => (E.scale i : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (n := 2) (by decide)).comp E.diverges
  filter_upwards [hi.eventually_ge_atTop (-t),hs.eventually_ge_atTop (-a+1)] with i hi hs s hmem
  have hpos := sq_pos_of_pos (E.scale_pos i)
  have hd : (E.scale i : ℝ)^2 ≤ E.depth i := by
    change _ ≤ (((E.index i : ℝ)+1)+t)*(E.scale i : ℝ)^2
    exact le_mul_of_one_le_left hpos.le (by change -t ≤ (E.index i : ℝ) at hi; linarith)
  exact ⟨by linarith only [hs,hd,hmem.1], h hmem⟩

abbrev interval (i : ℕ) : RealTimeInterval :=
  RealTimeInterval.openClosed (-E.depth i) 0 0 ⟨neg_neg_of_pos (E.depth_pos i),le_rfl⟩

abbrev slabSolution (i : ℕ) : SolutionOn (I := 𝓘(ℝ, Euc 4)) (M := S.Space) (E.interval i) :=
  ⟨(E.zoomSolution i).base⟩

theorem slab_ricci (i : ℕ) : RicciFlow.Geometry.Flow.IsRicciFlowOn
    (E.slabSolution i).base.metric (E.window i) :=
  ((B.ricci _).parabolic _ (sq_pos_of_pos (E.scale_pos i)) t).mono (fun _ => E.pretime_mem i)

theorem slab_kernel (i : ℕ) : IsEvolvingHeatKernelOn (E.slabSolution i).base.metric
    (E.window i) (E.zoomKernel i) :=
  ((B.rescaled _).parabolic_rescale (B.ricci _).metric_local_extension _
    (sq_pos_of_pos (E.scale_pos i)) t).mono (fun _ => E.pretime_mem i)

/-- The full compact smooth flow, including the marked terminal time before support restriction. -/
def slabFlow (i : ℕ) : MetricFlow.{u} (E.window i) := by
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (R.time 0) (R.pole 0)
  exact metricFlowOfRicciFlowOn ordConnected_Ioc (E.slab_ricci i) (E.slab_kernel i)

theorem greatest (i : ℕ) : IsGreatest (E.window i) 0 :=
  ⟨⟨neg_neg_of_pos (E.depth_pos i),le_rfl⟩, fun _ h => h.2⟩

def slabMeasure (i : ℕ) : (E.slabFlow i).ConjugateHeatFlow :=
  (E.slabFlow i).conjugateHeatKernelOfGreatest (E.greatest i) (E.point i).val

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
