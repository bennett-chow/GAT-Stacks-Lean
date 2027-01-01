/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedManifoldTwoPoleMassComparison
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-! # A common physical heat radius on the calibrated original closed stages -/
noncomputable section
open Set Filter Metric MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric RicciFlow.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h b L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  {P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q}
  {full : Q.times = Iic h} {hb : b < h}
  {z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩}
  {budget W : ℝ} {ε : ℕ → ℝ} {poles : ℕ → N}
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- For a fixed positive heat threshold the physical radius is chosen before the
scale, tangent time, chart row or center. A radius-three normalized ball carrying
interior-pole heat forces original terminal heat in the specified larger ball. -/
theorem OriginalCalibratedTangentStages.terminal_mass_near_all_based_heat_centers
    (C : P.OriginalCalibratedTangentStages full hb z budget ε poles W)
    (pole : Q.HasSingletonSlice h) {H : ℝ≥0} (conc : Q.flow.IsHConcentrated H)
    (times : ∀ o, b ∈ (P.poleRows o).times)
    (xs : ∀ o, (P.poleRows o).flow.Slice ⟨b, times o⟩)
    (pts : ∀ i, (xs (some i)).val = poles i)
    (converges : P.comparison.PointConvergesWithin (fun o => ⟨b, times o⟩) xs ∅)
    {β : ℝ} (pos : 0 < β) :
    ∃ A > (0 : ℝ), ∀ (k : ℕ) (s : ℝ), s < 0 →
      let c := (2 : ℝ≥0) ^ C.exponent k
      let t := b + s / (c : ℝ)^2
      ∀ (B : RetainedSliceProbabilityRows (C.stage k).poleRows (C.stage k).comparison s)
        (old : RetainedSliceProbabilityRows P.poleRows P.comparison t),
        old.row = C.row k ∘ B.row → ∀ᶠ n in atTop,
          let g := (C.stage k).metric (B.row n) s
          ∀ y, β ≤ ((C.stage k).sliceKernel s (B.row n)).real (riemannianClosedBallOf g y 3) →
            β / 2 ≤ (P.sliceKernel t (old.row n)).real
              (riemannianClosedBallOf g y ((c : ℝ) * A)) := by
  obtain ⟨A,hA,heavy⟩ := P.exists_ordinary_terminal_mass_radius_at_all_retained_closed_centers
    full pole conc hb times xs converges (r := 4) (by norm_num) pos
  refine ⟨A,hA,?_⟩
  intro k s negative c t B old aligned
  have early : t < b := add_lt_of_neg_right _
    (div_neg_of_neg_of_pos negative (sq_scale_pos (c := c)))
  have hc : 1 ≤ (c : ℝ) := by dsimp [c]; norm_cast; exact one_le_pow₀ (by norm_num)
  filter_upwards [heavy t early old, old.strict.tendsto_atTop.eventually
    (P.eventually_sliceKernel_probability_at_physical_time t (early.trans hb).le)]
    with n keep terminal
  let i := B.row n
  let j := C.row k i
  have rows : old.row n = j := congrFun aligned n
  have : IsProbabilityMeasure (P.sliceKernel t j) := rows ▸ terminal
  have live : s ∈ (closedPoleSlab ((C.stage k).depth i) 0 le_rfl).carrier :=
    (C.stage k).comparison.subset_domain (some i) (B.live (some n))
  have scaled (q : N) (R : ℝ) :
      riemannianClosedBallOf ((C.stage k).metric i s) q ((c : ℝ)*R) =
        riemannianClosedBallOf (P.metric j t) q R := by
    rw [(C.physical k i).2.1]
    change riemannianClosedBallOf
      (scaleMetric ((c : ℝ)^2) (sq_scale_pos (c := c)) (P.metric j t)) q _ = _
    simpa only [Real.sqrt_sq c.coe_nonneg] using
      riemannianClosedBallOf_scaleMetric ((c : ℝ)^2) (sq_scale_pos (c := c)) (P.metric j t) q R
  dsimp only at keep ⊢
  intro y mass
  have included : riemannianClosedBallOf ((C.stage k).metric i s) y 3 ⊆
      riemannianBallOf (P.metric j t) y 4 := by
    have inside := riemannianClosedBallOf_mono ((C.stage k).metric i s) y
      (show (3 : ℝ) ≤ (c : ℝ)*3 by linarith)
    rw [scaled y 3] at inside
    exact fun q hq => (inside hq).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 4)).mpr (by norm_num))
  have prob := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (P.metric j)
    ordConnected_Icc (P.ricciFlow j).locallySmooth (c := t)
  have hs := (C.physical k i).1 live
  have ht : t ∈ (closedPoleSlab (P.depth j) h hh).carrier := hs
  have bp : b ∈ (closedPoleSlab (P.depth j) h hh).carrier := times (some j)
  let := (prob ht b bp early.le).isProbabilityMeasure_conjugate
    le_rfl early.le le_rfl (poles j)
  rw [C.sliceKernel_eq_original_interior_pole k i live] at mass
  have base := mass.trans (measureReal_mono included)
  rw [rows,pts] at keep
  rw [rows,scaled]
  exact (keep y base).trans (measureReal_mono
    (fun q hq => le_of_lt (show riemannianEDistOf (P.metric j t) y q < ENNReal.ofReal A from hq)))

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
