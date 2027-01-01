/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWholeAtlasIsometry
import RicciFlow.VolumeDichotomy.ClosedLimitChartExcessIntegral
import RicciFlow.VolumeDichotomy.ClosedExcessSupportPartition

/-! # The limiting sum computes the true ordinary excess on the native slice -/

noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open MeasureTheory DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The limit of the physical weighted excess integrals is the intrinsic
ordinary excess of the prescribed compact seed on the selected regular slice.
The seed and the partition are evaluated on the same original atlas. -/
theorem original_partition_sum_eq_native_excess (σ : ℕ → ℕ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (t : (P.originalOpenPairs none).times) {A B : Type*} [Fintype A] [Fintype B]
    (a : A → ι) (b : B → ι) (ha : ∀ j, t.val ∈ interior (K (a j)).lim.times)
    (hb : ∀ k, t.val ∈ interior (K (b k)).lim.times) (pa : ∀ j, (K (a j)).lim.Carrier)
    (pb : ∀ k, (K (b k)).lim.Carrier)
    (w : ∀ j, (K (a j)).lim.Carrier → ℝ) (sw : ∀ j, ContMDiff (𝓡 (K (a j)).lim.dim) 𝓘(ℝ) ∞ (w j))
    (cw : ∀ j, HasCompactSupport (w j)) (f : ∀ k, (K (b k)).lim.Carrier → ℝ)
    (cf : ∀ k, HasCompactSupport (f k)) (l : ℝ) (hl : 0 ≤ l) :
    let n := Module.finrank ℝ E
    let F := (P.originalOpenPairs none).flow
    let V := P.originalAtlasSliceDomain σ K t n
    let G := (SliceManifold.metric F t n).restrictOpen V
    let e (x : V) := SliceManifold.toSlice (F := F) t.2 x.val
    let A₀ j := (K (a j)).lim.slice ⟨t, interior_subset (ha j)⟩
    let B₀ k := (K (b k)).lim.slice ⟨t, interior_subset (hb k)⟩
    let v j (y : (K (a j)).lim.Carrier) := ∑ k, (B₀ k).extend (f k) 0 (A₀ j y)
    let excess m := max (Real.sqrt m - l) 0
    ∀ [SigmaCompactSpace V] (u : V → ℝ), ContMDiff (𝓡 n) 𝓘(ℝ) ∞ u →
      (∀ z, (∑ k, (B₀ k).extend (f k) 0 z) = e.extend u 0 z) →
      (∀ k x, x ∈ tsupport (f k) → ∑ j, (A₀ j).extend (w j) 0 (B₀ k x) = 1) →
      (∑ j, ∫ y, w j y * excess (normGradSqFun ((K (a j)).lim.metric t) (v j) y)
        ∂riemannianVolumeMeasure (𝓡 (K (a j)).lim.dim) (K (a j)).lim.Carrier
          ((K (a j)).lim.metric t)) =
        ∫ y, excess (normGradSqFun G u y) ∂riemannianVolumeMeasure (𝓡 n) V G := by
  classical
  intro n F V G e A₀ B₀ v excess _ u su recover partition
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let μ := riemannianVolumeMeasure (𝓡 n) V G
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have ie : Injective e := (SliceManifold.injective_toSlice t.2).comp Subtype.val_injective
  choose aV da ia ga ea using fun j =>
    P.original_whole_chart_in_native_slice σ K t (a j) (ha j) (pa j)
  choose bV db ib _ eb using fun k =>
    P.original_whole_chart_in_native_slice σ K t (b k) (hb k) (pb k)
  have ae j z : e (aV j z) = A₀ j z := ea j z
  have be k z : e (bV k z) = B₀ k z := eb k z
  let W j := (aV j).extend (w j) 0
  let U y := excess (normGradSqFun G u y)
  have uc : Continuous U :=
    ((Real.continuous_sqrt.comp (normGradSqFun_contMDiff G su).continuous).sub
      continuous_const).max continuous_const
  have av (j : A) : v j = u ∘ aV j := by
    funext z
    have cv := recover (A₀ j z)
    exact cv.trans ((congrArg (e.extend u 0) (ae j z).symm).trans (ie.extend_apply u 0 _))
  have sum : (fun y => ∑ k, (bV k).extend (f k) 0 y) = u := by
    funext y
    calc
      _ = ∑ k, (B₀ k).extend (f k) 0 (e y) := Finset.sum_congr rfl fun k _ =>
        closedChart_extend_through_injective_slice (bV k) e (B₀ k) (eb k) (ib k) ie (f k) y
      _ = _ := (recover (e y)).trans (ie.extend_apply u 0 y)
  have incl : support U ⊆ ⋃ k, bV k '' tsupport (f k) := by
    have bound := closedChart_gradient_excess_support_of_finite_sum G bV
      (fun k => (db k).contMDiff.continuous) ib f cf l hl
    let supp (v : V → ℝ) := support (fun z => max (Real.sqrt (normGradSqFun G v z) - l) 0)
    exact (congrArg supp sum).ge.trans bound
  apply closedSlice_integral_of_limit_chart_partition μ W U _
  · intro j
    have sc := closedLine_compact_chart_seed_smooth (aV j) (da j) (ia j) (sw j) (cw j)
    have comp : HasCompactSupport (W j) := by
      change IsCompact (tsupport ((aV j).extend (w j) 0))
      rw [(cw j).tsupport_extend_zero (da j).contMDiff.continuous (ia j)]
      exact (cw j).image (da j).contMDiff.continuous
    exact (sc.continuous.mul uc).integrable_of_hasCompactSupport comp.mul_right
  · intro j
    rw [av]
    exact closedChart_weighted_excess_on_limit_slice G _ (aV j) (da j) (ia j) (ga j) (w j) u su l
  · intro y hy
    obtain ⟨k,x,hx,rfl⟩ := mem_iUnion.mp (incl hy)
    calc
      _ = ∑ j, (A₀ j).extend (w j) 0 (e (bV k x)) := Finset.sum_congr rfl fun j _ =>
        closedChart_extend_through_injective_slice (aV j) e (A₀ j) (ea j) (ia j) ie (w j) _
      _ = _ := (congrArg (fun y => ∑ j, (A₀ j).extend (w j) 0 y) (be k x)).trans
        (partition k x hx)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
