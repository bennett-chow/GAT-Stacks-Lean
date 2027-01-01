/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CalibratedDiagonalForAllClosedHeatCenters
import RicciFlow.VolumeDichotomy.RetainedOuterTangentOnRepresentativeRows
import RicciFlow.VolumeDichotomy.ClosedOriginalCalibratedTangentStages

/-! # The presented tangent carrying the original entropy and both heat-center estimates -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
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

set_option maxHeartbeats 1600000 in
-- The retained target and its presentation reduce through two independently indexed extractions.
set_option backward.isDefEq.respectTransparency false in
/-- Choose closed rows after fixing the target and its representative subsequence.
The same entropy-calibrated rows now supply both heat-center estimates at the
prescribed negative time. The tangent and physical poles are unchanged. -/
theorem OriginalCalibratedTangentStages.presented_tangent_with_closed_heat_center_tests
    (C : P.OriginalCalibratedTangentStages full hb z budget ε poles W)
    (T : ClosedTangentSourceLimit (E := E) (N := N)
      (fun k => closedTangentSourcePair (closedLimitInteriorPast Q full hb) z
        ((2 : ℝ≥0) ^ C.exponent k)) (-budget))
    (κ : ℕ → ℕ) (mono : StrictMono κ) (s : ℝ) (pos : ∀ k, 0 < ε k)
    (vanish : Tendsto ε atTop (𝓝 0)) (row : ℕ → ℕ → ℕ) (strict : ∀ k, StrictMono (row k))
    (tested : ∀ m : ℕ, ∃ γ > (0 : ℝ), ∀ᶠ n in atTop, ∀ᶠ j in atTop,
      let k := T.seq (κ n)
      let i := row k j
      ClosedHeatCenterBoundsAtScale ((C.stage k).metric i s) ((C.stage k).sliceKernel s i)
        (1/((m:ℝ)+1)) (ε k) γ (((2 : ℝ≥0) ^ C.exponent k : ℝ≥0) : ℝ)) :
    ∃ (X : ClosedInteriorPresentedTangentWithClosedComparison (E := E) (N := N) Q full hb z
        (-budget)) (index : ℕ → ℕ),
      X.tangent = T.limit ∧ StrictMono index ∧
        (∀ n, X.presentation.rowAlmostSelfsimilar n 0 (X.presentation.pole n)
          (ε (T.seq (κ n))) 1) ∧ Tendsto X.presentation.unitNashAnchor atTop (𝓝 W) ∧
        ClosedHeatCenterRicciAndVolume (fun n => X.presentation.metric n s)
          (X.presentation.sliceKernel s) ∧
        ∀ n, X.presentation.pole n = poles (index n) := by
  classical
  let stage (n : ℕ) := T.seq (κ n)
  let scale (n : ℕ) := (2 : ℝ≥0) ^ C.exponent (stage n)
  have increasing : StrictMono stage := T.strict.comp mono
  let R n := (C.stage (stage n)).subsequence (row (stage n)) (strict (stage n)).tendsto_atTop
  have scales : StrictMono (fun n => (scale n : ℝ)) := by
    intro n m hm
    simpa only [scale,NNReal.coe_pow,NNReal.coe_ofNat] using
      pow_lt_pow_right₀ (by norm_num : 1 < (2 : ℝ)) (C.growing (increasing hm))
  have growth : Tendsto (fun n => (scale n : ℝ)) atTop atTop := by
    simpa only [scale, Function.comp_def, NNReal.coe_pow, NNReal.coe_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℝ))).comp
        ((C.growing.comp increasing).tendsto_atTop)
  obtain ⟨U,useq,limit,_⟩ := T.exists_on_represented_rows κ mono
  obtain ⟨D,_,_,_,indices,ss,nash,bounds⟩ :=
    U.exists_calibrated_rows_with_all_closed_heat_center_tests R
      (fun n => C.row (stage n) ∘ row (stage n))
      (fun n => (C.strict (stage n)).comp (strict (stage n))) s
      (ε ∘ stage) (fun n => (scale n : ℝ)) (C.anchor ∘ stage) W
      (fun n => pos _) (vanish.comp increasing.tendsto_atTop) growth
      (C.zeroAge.comp increasing.tendsto_atTop)
      (fun n => (strict (stage n)).tendsto_atTop.eventually (C.similar _))
      (fun n => (C.atScale _).comp (strict (stage n)).tendsto_atTop) tested
  let Y := U.withRows D
  let X := Y.toClosedTangentSourceLimit.toInteriorPresentedWithClosedComparison
    (scale := scale) (scales.comp Y.strict) (growth.comp Y.strict.tendsto_atTop)
    Y.presentation_complete Y.presentation_separable
  let index n := C.row (stage (U.seq n)) (row (stage (U.seq n)) (D.inner (U.seq n)))
  refine ⟨X,index,limit,indices,?_,nash,bounds,?_⟩
  · intro n
    have same : U.seq n = n := congrFun useq n
    exact (congrArg (fun j => X.presentation.rowAlmostSelfsimilar n 0 (X.presentation.pole n)
      (ε (stage j)) 1) same).mp (ss n)
  · intro n
    exact (Y.pole_eq n).trans (C.physical _ _).2.2

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
