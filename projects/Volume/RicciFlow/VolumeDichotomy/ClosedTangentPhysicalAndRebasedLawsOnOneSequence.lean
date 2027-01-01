/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RetainedProbabilitiesAtTwoPhysicalClocks
import RicciFlow.VolumeDichotomy.SelectedPhysicalSlicesOnBothTangentComparisons
import RicciFlow.VolumeDichotomy.ClosedTangentAllComparisonsOnOneOriginalDiagonal
import RicciFlow.VolumeDichotomy.ClosedInteriorPoleTransportToOriginalLaw

/-! # Preserving both closed-kernel laws on the physical rows of the selected tangent -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff Topology ENNReal NNReal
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

/-- Keep the prescribed tangent and its outer maps. At one negative time with regular
physical sources, both the original terminal laws and the rebased laws converge
on the same closed indices at every scale, in their specified comparison maps.
All compact metric, volume and kernel tests are available along this choice. -/
theorem OriginalCalibratedTangentStages.exists_physical_and_rebased_laws_on_one_sequence
    (C : P.OriginalCalibratedTangentStages full hb z budget ε poles W)
    (conc : (closedLimitStrictPast Q full).IsHConcentrated
      (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (pos : ∀ k, 0 < ε k) (vanish : Tendsto ε atTop (𝓝 0))
    (regular : ∀ᵐ t : ℝ, ∀ ht : t < h, ∀ x : (closedLimitStrictPast Q full).Slice ⟨t, ht⟩,
      (closedLimitStrictPast Q full).HasLocalDimension ⟨⟨t, ht⟩, x⟩ 4)
    (T : ClosedTangentSourceLimit (E := E) (N := N)
      (fun k => closedTangentSourcePair (closedLimitInteriorPast Q full hb) z
        ((2 : ℝ≥0) ^ C.exponent k)) (-budget)) :
    let G := closedLimitInteriorPast Q full hb
    let scale k := (2 : ℝ≥0)^C.exponent k
    let F k := closedTangentSourcePair G z (scale k)
    let q n := scale (T.seq n)
    letI : ∀ n, NeZero (q n) :=
      fun n => inferInstanceAs (NeZero ((2 : ℝ≥0) ^ C.exponent (T.seq n)))
      ∃ S : SelectedInteriorTangentSlices Q full hb z T.limit q,
        S.time ∈ Ioo (-2 : ℝ) (-1) ∧
        ∃ (O : RetainedSliceProbabilityRows (varyingFamily (fun n => F (T.seq n)) T.limit)
          T.comparison S.time)
          (B : ∀ k, RetainedSliceProbabilityRows (C.stage k).poleRows (C.stage k).comparison S.time)
          (old : ∀ k, RetainedSliceProbabilityRows P.poleRows P.comparison
            (b + S.time / (scale k : ℝ)^2)),
          S.subseq = O.row ∧ HEq S.correspondence (T.comparison.reindex (Option.map O.row)) ∧
            (∀ k, (old k).row = C.row k ∘ (B k).row) ∧
            C.RealizesPrescribedTests T ⟨S.time, S.negative.le⟩ O B := by
  classical
  intro G scale F q
  let : ∀ k, NeZero (scale k) := fun k => inferInstanceAs (NeZero ((2 : ℝ≥0)^C.exponent k))
  let : ∀ n, NeZero (q n) := fun n => inferInstanceAs (NeZero (scale (T.seq n)))
  choose U V hU hV aligned using fun k =>
    exists_aligned_retained_probability_rows_at_two_clocks P.poleRows P.comparison
      (C.stage k).poleRows (C.stage k).comparison P.converges (C.stage k).converges
      ordConnected_Iic ordConnected_Iic (C.row k) (C.strict k)
  let shifted k := parabolicTimes (U k) (scale k) (-((scale k : ℝ)^2 * b))
  have divergence : Tendsto (fun k => (scale k : ℝ)) atTop atTop := by
    simpa only [scale, Function.comp_def, NNReal.coe_pow, NNReal.coe_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℝ))).comp C.growing.tendsto_atTop
  obtain ⟨S,band,avoid,O,src,maps,_⟩ := T.exists_physical_slices_avoiding_prescribed_null_sets
    scale C.stage (fun k => V k ∪ shifted k) (fun k => measure_union_null (hV k)
      (volume_parabolicTimes_eq_zero (c := scale k) (t₀ := -((scale k : ℝ)^2 * b)) (hU k)))
    divergence regular
  let time k := b + S.time / (scale k : ℝ)^2
  have earlier k : time k < b := by
    exact add_lt_of_neg_right _ (div_neg_of_neg_of_pos S.negative (sq_scale_pos (c := scale k)))
  have oldGood k : time k ∈ Iic h \ U k := by
    refine ⟨(earlier k).le.trans hb.le,?_⟩
    intro bad
    apply avoid k
    apply Or.inr
    change (S.time - -((scale k : ℝ)^2 * b)) / (scale k : ℝ)^2 ∈ U k
    rwa [normalizedPast_old_time]
  have newGood k : S.time ∈ Iic (0 : ℝ) \ V k :=
    ⟨S.negative.le,fun bad => avoid k (Or.inl bad)⟩
  choose old B same using fun k => aligned k (time k) (oldGood k) S.time (newGood k)
  exact ⟨S,band,O,B,old,src,maps,same,
    C.realizes_prescribed_tests_on_retained_rows T ⟨S.time,S.negative.le⟩ O B conc pos vanish⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
