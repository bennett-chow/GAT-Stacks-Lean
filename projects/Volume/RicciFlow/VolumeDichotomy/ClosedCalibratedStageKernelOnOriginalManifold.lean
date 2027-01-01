/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalCalibratedTangentStages
import RicciFlow.VolumeDichotomy.ClosedActualSliceChartMeasure
import RicciFlow.VolumeDichotomy.ClosedRebasedKernelCoordinates
import RicciFlow.VolumeDichotomy.RegularSliceComparison

/-! # Both terminal kernels on the closed manifold at a calibrated tangent scale -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h b L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  {P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q}
  {full : Q.times = Iic h} {hb : b < h}
  {z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩}
  {budget W : ℝ} {ε : ℕ → ℝ} {poles : ℕ → N}

/-- The scaled stage's distinguished law is precisely the ordinary conjugate
measure of the original metric based at the prescribed interior pole, even at age zero. -/
theorem OriginalCalibratedTangentStages.sliceKernel_eq_original_interior_pole
    (C : P.OriginalCalibratedTangentStages full hb z budget ε poles W)
    (k i : ℕ) {s : ℝ} (hs : s ∈ (closedPoleSlab ((C.stage k).depth i) 0 (le_refl 0)).carrier) :
    let c := (2 : ℝ≥0)^C.exponent k
    let j := C.row k i
    (C.stage k).sliceKernel s i = conjugateKernelMeasure (P.metric j)
      (heatKernelOverOfLocallySmooth _ ordConnected_Icc (P.ricciFlow j).locallySmooth)
      b (poles j) (b + s / (c : ℝ)^2) := by
  intro c j
  let S := C.stage k
  let n := S.depth i
  let a := (c : ℝ)^2
  have ha : 0 < a := sq_scale_pos (c := c)
  have top : (0 : ℝ) ∈ (closedPoleSlab n 0 (le_refl 0)).carrier := right_mem_Icc.mpr
    (by linarith [Nat.cast_nonneg (α := ℝ) n])
  obtain ⟨clock,metric,pole⟩ := C.physical k i
  have scaled (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
      (hg : IsRicciFlowOn g (closedPoleSlab n 0 (le_refl 0)).carrier)
      (eq : g = rescaledMetricFamily (P.metric j) a ha b) :
      conjugateKernelMeasure g (heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth)
        0 (poles j) s = conjugateKernelMeasure (P.metric j)
        (heatKernelOverOfLocallySmooth _ ordConnected_Icc (P.ricciFlow j).locallySmooth)
        b (poles j) (b + s / a) := by
    subst g
    simpa only [zero_div,add_zero] using closed_rescaled_conjugateKernelMeasure_eq
      (P.metric j) (P.ricciFlow j) a ha b n clock hs top hs.2 (poles j)
  unfold sliceKernel
  rw [pole]
  exact scaled _ (S.ricciFlow i) metric

/-- On the same closed row and at the same earlier time, support inclusion gives the
unscaled terminal measure used by physical chart exhaustion and the scaled stage
measure used by the prescribed tangent comparison. Both identities hold as measures. -/
theorem OriginalCalibratedTangentStages.both_native_laws_map_to_prescribed_chart_measures
    (C : P.OriginalCalibratedTangentStages full hb z budget ε poles W)
    (k i : ℕ) {s : ℝ} (hs : s ∈ (closedPoleSlab ((C.stage k).depth i) 0 (le_refl 0)).carrier)
    (negative : s < 0) :
    let c := (2 : ℝ≥0)^C.exponent k
    let j := C.row k i
    let old := P.poleRows (some j)
    let τ : old.times := ⟨b + s / (c : ℝ)^2, (C.physical k i).1 hs⟩
    ∀ (B : old.times) (_time : (B : ℝ) = b) (p : old.flow.Slice B) (_ : (p.val : N) = poles j)
      (order : τ ≤ B),
      (old.conjugate.probability τ).toMeasure.map (fun y => (y.val : N)) = P.sliceKernel τ j ∧
      (old.flow.kernel τ B order p).map (fun y => (y.val : N)) = (C.stage k).sliceKernel s i := by
  intro c j old τ B time p point order
  have before : (τ : ℝ) < h :=
    (add_lt_of_neg_right _ (div_neg_of_neg_of_pos negative (sq_scale_pos (c := c)))).trans hb
  constructor
  · unfold sliceKernel
    rw [conjugateKernelMeasure_of_lt _ _ before]
    exact closedActualSlice_probability_map hh (P.depth j) (P.metric j) (P.ricciFlow j) (P.pole j)
      τ before
  · rw [C.sliceKernel_eq_original_interior_pole k i hs]
    have eq := closedPoleHeatPair_map_transition hh (P.depth j) (P.metric j) (P.ricciFlow j)
      (P.pole j) τ B order p
    exact eq.trans (by rw [time,point])

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
