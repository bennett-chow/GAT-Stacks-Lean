/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRetainedMassAtEveryPhysicalCenter
import RicciFlow.VolumeDichotomy.ClosedCalibratedStageKernelOnOriginalManifold

/-! # Transport of mass between the two original poles in ordinary manifold balls -/
noncomputable section
open Set Filter Metric MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric RicciFlow.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The native ball centered at the specified ordinary point has exactly the same
mass as the ordinary Riemannian ball under the literal support inclusion. -/
theorem closed_native_ball_real_eq_ordinary_ball_real {h : ℝ} (hh : 0 ≤ h) (n : ℕ)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : IsRicciFlowOn g (closedPoleSlab n h hh).carrier) (p : N)
    (s : (closedPoleSlab n h hh).carrier) (before : (s : ℝ) < h) (z : N) (r : ℝ) :
    let Q := closedPoleHeatPair hh n g hg p
    letI := Q.flow.measurableSpace s
    letI := Q.flow.metric s
    let q := (closedPoleFullSliceIsometry hh n g hg p s before).symm
      ((RiemannianSlice.ofManifold (g s)) z)
    ∀ μ : Measure (Q.flow.Slice s), μ.real (ball q r) =
      (μ.map (fun y => (y.val : N))).real (riemannianBallOf (g s) z r) := by
  intro Q q μ
  let := Q.flow.metric s
  let := Q.flow.measurableSpace s
  let := Q.flow.borelSpace s
  let e := closedPoleFullSliceIsometry hh n g hg p s before
  have coord : (q.val : N) = z := by
    rw [← closedPoleFullSliceIsometry_coordinates hh n g hg p s before q]
    exact (congrArg (RiemannianSlice.ofManifold (g s)).symm (e.apply_symm_apply _)).trans
      ((RiemannianSlice.ofManifold (g s)).symm_apply_apply z)
  let includePoint : Q.flow.Slice s → N := fun y => (y.val : N)
  let U : Set N := riemannianBallOf (M := N) (g s) z r
  have sets : ball q r = includePoint ⁻¹' U := by
    ext y
    change dist y q < r ↔ riemannianEDistOf (M := N) (g s) z (y.val : N) < ENNReal.ofReal r
    rw [← edist_lt_ofReal,edist_comm y q,← coord]
    rfl
  rw [sets]
  have incl : Measurable includePoint := measurable_subtype_coe
  have measurable : MeasurableSet U :=
    (isOpen_lt (continuous_riemannianEDistOf (g s) z) continuous_const).measurableSet
  exact congrArg ENNReal.toReal (Measure.map_apply (μ := μ) incl measurable).symm

namespace ClosedNoncollapsedLimitPresentation
variable {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- A radius chosen before the earlier time and before any extraction transfers the
interior-pole kernel mass to the original terminal kernel, on literal manifold balls. -/
theorem exists_ordinary_terminal_mass_radius_at_all_retained_closed_centers
    (full : Q.times = Iic h) (pole : Q.HasSingletonSlice h) {H : ℝ≥0}
    (conc : Q.flow.IsHConcentrated H) {b : ℝ} (hb : b < h)
    (times : ∀ o, b ∈ (P.poleRows o).times)
    (xs : ∀ o, (P.poleRows o).flow.Slice ⟨b, times o⟩)
    (points : P.comparison.PointConvergesWithin (fun o => ⟨b, times o⟩) xs ∅)
    {r β : ℝ} (hr : 0 < r) (hβ : 0 < β) :
    ∃ A > (0 : ℝ), ∀ t < b, ∀ B : RetainedSliceProbabilityRows P.poleRows P.comparison t,
      ∀ᶠ n in atTop, let i := B.row n
        ∀ z : N, β ≤ (conjugateKernelMeasure (P.metric i)
          (heatKernelOverOfLocallySmooth _ ordConnected_Icc (P.ricciFlow i).locallySmooth)
          b (xs (some i)).val t).real (riemannianBallOf (P.metric i t) z r) →
          β/2 ≤ (P.sliceKernel t i).real (riemannianBallOf (P.metric i t) z A) := by
  obtain ⟨A,hA,heavy⟩ := P.exists_original_terminal_mass_radius_for_all_retained_centers
    full pole conc b times xs points r β hr hβ
  refine ⟨A,hA,?_⟩
  intro t before B
  filter_upwards [heavy t before B] with n keep
  intro i
  let T := P.poleRows (some i)
  let s : T.times := ⟨t,P.comparison.subset_domain (some i) (B.live (some n))⟩
  let a : T.times := ⟨b,times (some i)⟩
  let := T.flow.metric s
  let := T.flow.measurableSpace s
  let := T.flow.borelSpace s
  let e := closedPoleFullSliceIsometry hh (P.depth i) (P.metric i) (P.ricciFlow i)
    (P.pole i) s (before.trans hb)
  intro z mass
  let raw := closedPoleHeatPair hh (P.depth i) (P.metric i) (P.ricciFlow i) (P.pole i)
  let := raw.flow.metric s
  let q : T.flow.Slice s := e.symm ((RiemannianSlice.ofManifold (P.metric i t)) z)
  have original := closed_native_ball_real_eq_ordinary_ball_real hh (P.depth i) (P.metric i)
    (P.ricciFlow i) (P.pole i) s (before.trans hb) z A (T.conjugate.probability s).toMeasure
  have based := closed_native_ball_real_eq_ordinary_ball_real hh (P.depth i) (P.metric i)
    (P.ricciFlow i) (P.pole i) s (before.trans hb) z r (T.flow.kernel s a before.le (xs (some i)))
  have kernelEq := closedPoleHeatPair_map_transition hh (P.depth i) (P.metric i)
    (P.ricciFlow i) (P.pole i) s a before.le (xs (some i))
  let U : Set N := riemannianBallOf (P.metric i t) z r
  have first := based.trans (congrArg (fun m : Measure N => m.real U) kernelEq)
  have last : (T.conjugate.probability s).toMeasure.map (fun y => (y.val : N)) =
      P.sliceKernel t i := by
    unfold sliceKernel
    rw [conjugateKernelMeasure_of_lt _ _ (before.trans hb)]
    exact closedActualSlice_probability_map hh (P.depth i) (P.metric i) (P.ricciFlow i)
      (P.pole i) s (before.trans hb)
  have fin := original.trans (congrArg
    (fun m : Measure N => m.real (riemannianBallOf (P.metric i t) z A)) last)
  exact (keep before.le q (mass.trans_eq first.symm)).trans_eq fin

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
