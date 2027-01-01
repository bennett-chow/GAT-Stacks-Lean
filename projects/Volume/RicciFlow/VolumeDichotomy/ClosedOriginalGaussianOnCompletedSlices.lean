/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedGaussianHeightFactorProjection
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSliceRange

/-! # Gaussian and transverse marginals on the completion of the original atlas -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The real factor agrees with the extracted height on the actual atlas. Its earlier
image has full kernel mass, and later chart poles are dense, so both marginal conclusions
hold at every point of the original slices. -/
theorem original_completed_slices_gaussian_and_projected_laws (dim : Module.finrank ℝ E = 4)
    (σ : ℕ → ℕ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) :
    let F := (P.originalOpenPairs none).flow
    let V (t : (P.originalOpenPairs none).times) := P.originalAtlasSliceDomain σ K t 4
    let m (t : (P.originalOpenPairs none).times) (x : V t) :=
      SliceManifold.toSlice (F := F) t.2 x.val
    ∀ (u : F.SpaceTime → ℝ) (X : (P.originalOpenPairs none).times → Type u)
      [∀ t, MetricSpace (X t)] (e : ∀ t, WithLp 2 (X t × ℝ) ≃ᵢ F.Slice t),
      (∀ t, DenseRange (m t)) →
      (∀ s t (hst : s < t) p, F.kernel s t hst.le p (range (m s)) = 1) →
      (∀ t x, closedLineFactorReal F X e t (m t x) = u ⟨t,m t x⟩) →
      (∀ b (t : (K b).lim.times), t.val ∈ interior (K b).lim.times →
        ∀ (q : (K b).lim.Carrier) (s : (P.originalOpenPairs none).times) (hst : s.val < t.val),
          let z := (K b).lim.toSpaceTime (q,t)
          (F.kernel s z.time hst.le z.point).map (fun y => u ⟨s,y⟩) =
            gaussianReal (u z) (2 * Real.toNNReal (t.val-s.val))) →
      (∀ s t (hst : s < t) p, (F.kernel s t hst.le p).map (closedLineFactorReal F X e s) =
        gaussianReal (closedLineFactorReal F X e t p) (2 * Real.toNNReal ((t : ℝ) - s))) ∧
        ClosedLineFactorProjectedIndependence F X e := by
  intro F V m u X _ e dense mass agree charts
  have rows (s t : (P.originalOpenPairs none).times) (before : s < t) (x : V t) :
      (F.kernel s t before.le (m t x)).map (closedLineFactorReal F X e s) =
        gaussianReal (closedLineFactorReal F X e t (m t x)) (2 * Real.toNNReal ((t : ℝ) - s)) := by
    let μ := F.kernel s t before.le (m t x)
    have op : IsOpen (range (m s)) := ((SliceManifold.isOpenEmbedding_toSlice_of_ne_zero
      (F := F) s.2 (by decide : 4 ≠ 0)).comp (V s).isOpenEmbedding').isOpen_range
    have ae : range (m s) ∈ ae μ := by
      exact (mem_ae_iff_prob_eq_one op.measurableSet).mpr (mass s t before (m t x))
    have equal : (closedLineFactorReal F X e s) =ᵐ[μ] fun y => u ⟨s,y⟩ := by
      filter_upwards [ae] with y hy
      obtain ⟨a,rfl⟩ := hy
      exact agree s a
    rw [show (F.kernel s t before.le (m t x)).map (closedLineFactorReal F X e s) =
      μ.map (fun y => u ⟨s,y⟩) from Measure.map_congr equal, agree]
    have hx : m t x ∈ range (m t) := mem_range_self x
    rw [show range (m t) = _ from P.original_atlas_slice_range σ K t dim] at hx
    obtain ⟨b,q,hq⟩ := mem_iUnion.mp hx
    have row := charts b.val ⟨t.val,interior_subset b.property⟩ b.property q s before
    let z := (K b.val).lim.slice ⟨t.val,interior_subset b.property⟩ q
    change (F.kernel s t before.le z).map (fun y => u ⟨s,y⟩) =
      gaussianReal (u ⟨t,z⟩) (2 * Real.toNNReal ((t : ℝ) - s)) at row
    rw [show z = m t x from hq] at row
    exact row
  refine ⟨fun s t hst => closedLine_gaussian_law_of_dense_poles F s t hst.le _ _
    (closedLineFactorReal_continuous F X e s) (closedLineFactorReal_continuous F X e t)
    (m t) (dense t) (rows s t hst),?_⟩
  exact closedLine_projected_independence_of_dense_gaussian_heights F X e
    (fun s t hst => ⟨↥(V t),m t,dense t,rows s t hst⟩)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
