/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SelectedSlicesOnPresentedCorrespondence
import RicciFlow.VolumeDichotomy.ClosedTangentCommonTimeForInnerAndOuterMeasures

/-! # One physical regular time for both levels of the prescribed tangent comparison -/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal Manifold ContDiff
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h b L : ℝ} {Q : MetricFlowPair.{u} (Iic h)} {full : Q.times = Iic h} {hb : b < h}
  {z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩}
  (scale : ℕ → ℝ≥0) [∀ n, NeZero (scale n)]

/-- The same negative time and same outer row indices supply the physical
four-dimensional manifold slices, outer convergence and strict convergence of
every closed stage. No fresh tangent or comparison is selected. -/
theorem ClosedTangentSourceLimit.exists_physical_slices_avoiding_prescribed_null_sets
    (T : ClosedTangentSourceLimit (E := E) (N := N)
      (fun k => closedTangentSourcePair (closedLimitInteriorPast Q full hb) z (scale k)) L)
    (P : ∀ k, ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L
      (closedTangentSourcePair (closedLimitInteriorPast Q full hb) z (scale k)))
    (excluded : ℕ → Set ℝ) (null : ∀ k, volume (excluded k) = 0)
    (diverges : Tendsto (fun k => (scale k : ℝ)) atTop atTop)
    (regular : ∀ᵐ t : ℝ, ∀ ht : t < h, ∀ x : (closedLimitStrictPast Q full).Slice ⟨t, ht⟩,
      (closedLimitStrictPast Q full).HasLocalDimension ⟨⟨t, ht⟩, x⟩ 4) :
    let G := closedLimitInteriorPast Q full hb
    let outer := varyingFamily (fun n => closedTangentSourcePair G z (scale (T.seq n))) T.limit
    let q n := scale (T.seq n)
    letI : ∀ n, NeZero (q n) := fun _ => inferInstanceAs (NeZero (scale _))
    ∃ S : SelectedInteriorTangentSlices Q full hb z T.limit q,
      S.time ∈ Ioo (-2 : ℝ) (-1) ∧ (∀ k, S.time ∉ excluded k) ∧
      ∃ O : RetainedSliceProbabilityRows outer T.comparison S.time,
        S.subseq = O.row ∧ HEq S.correspondence (T.comparison.reindex (Option.map O.row)) ∧
          ∀ k, Nonempty (RetainedSliceProbabilityRows (P k).poleRows (P k).comparison S.time) := by
  intro G outer q
  let : ∀ n, NeZero (q n) := fun n => inferInstanceAs (NeZero (scale (T.seq n)))
  let good : Set ℝ := {t | ∀ ht : t < h, ∀ x : (closedLimitStrictPast Q full).Slice ⟨t, ht⟩,
    (closedLimitStrictPast Q full).HasLocalDimension ⟨⟨t, ht⟩, x⟩ 4}
  have zero : volume (Iio h \ good) = 0 :=
    measure_mono_null (fun _ ht => ht.2) (ae_iff.mp regular)
  let bad k := parabolicTimes (Iio h \ good) (scale k) (-((scale k : ℝ)^2 * b))
  obtain ⟨s, band, avoid, ⟨O⟩, inner⟩ := T.exists_common_retained_time_for_all_presentations P
    (fun k => bad k ∪ excluded k) (fun k => measure_union_null
      (volume_parabolicTimes_eq_zero (c := scale k) (t₀ := -((scale k : ℝ)^2 * b)) zero) (null k))
  have negative : s < 0 := band.2.trans (by norm_num)
  let κ := O.row
  have clockGood (i : ℕ) : b + s / (q (κ i) : ℝ)^2 ∈ good := by
    apply Classical.byContradiction
    intro fail
    apply fun mem => avoid (T.seq (κ i)) (Or.inl mem)
    change (s - -((q (κ i) : ℝ)^2 * b)) / (q (κ i) : ℝ)^2 ∈ Iio h \ good
    rw [normalizedPast_old_time]
    have hd := div_neg_of_neg_of_pos negative (sq_scale_pos (c := q (κ i)))
    exact ⟨show b + s / (q (κ i) : ℝ)^2 < h by linarith, fail⟩
  let orig (o : Option ℕ) := outer (o.map κ)
  let K (o : Option ℕ) : MetricFlowPair.{u} (Iic 0) :=
    equalAmbientPair (orig o) (by cases o <;> rfl)
  let C := T.comparison.reindex (Option.map κ)
  have cv : ConvergesWithinOnCompacts K C {s} :=
    convergesWithinOnCompacts_equalAmbient orig C (fun o => by cases o <;> rfl) O.convergence
  have transport (R : Option ℕ → MetricFlowPair.{u} (Iic 0)) (eq : K = R) :
      ∃ D : Correspondence.{u, u} (fun o => (R o).flow) (Iic 0), HEq D C ∧
        (∀ t, CompleteSpace (D.Space t)) ∧ (∀ t, SeparableSpace (D.Space t)) ∧
        ConvergesWithinOnCompacts R D {s} := by
    subst R
    exact ⟨C, HEq.rfl, T.complete, T.separable, cv⟩
  let R := interiorTangentSourceFamily Q full hb z T.limit q κ
  have eq : K = R := by funext o; cases o <;> rfl
  obtain ⟨D, shared, complete, sep, conv⟩ := transport R eq
  have mem (o : Option ℕ) : s ∈ (R o).times := by
    cases o with
    | none => exact T.all_times.ge negative.le
    | some n => exact standardTangentFamily_source_mem_times G z T.limit q negative (κ n)
  have limit : Tendsto (fun n => (q (κ n) : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp
      ((diverges.comp T.strict.tendsto_atTop).comp O.strict.tendsto_atTop)
  let S : SelectedInteriorTangentSlices Q full hb z T.limit q := {
    subseq := κ, strict := O.strict, time := s, negative := negative, mem_times := mem,
    native_mem_times := fun n => mem (some n), correspondence := D, complete := complete,
    separable := sep, convergence := conv,
    physical_tendsto := by
      simpa only [add_zero] using tendsto_const_nhds.add (limit.const_div_atTop s)
    physical_good := by
      intro n x
      have phys := clockGood n
      rw [← interiorRescaledPhysicalTime_coe Q full hb z (q (κ n)) ⟨s, mem (some n)⟩] at phys
      exact phys _ x }
  exact ⟨S, band, fun k mem => avoid k (Or.inr mem), O, rfl, shared, inner⟩

/-- The same negative time and same outer row indices supply the physical
four-dimensional manifold slices, outer convergence and strict convergence of
every closed stage. No fresh tangent or comparison is selected. -/
theorem ClosedTangentSourceLimit.exists_physical_slices_retaining_all_closed_stages
    (T : ClosedTangentSourceLimit (E := E) (N := N)
      (fun k => closedTangentSourcePair (closedLimitInteriorPast Q full hb) z (scale k)) L)
    (P : ∀ k, ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L
      (closedTangentSourcePair (closedLimitInteriorPast Q full hb) z (scale k)))
    (diverges : Tendsto (fun k => (scale k : ℝ)) atTop atTop)
    (regular : ∀ᵐ t : ℝ, ∀ ht : t < h, ∀ x : (closedLimitStrictPast Q full).Slice ⟨t, ht⟩,
      (closedLimitStrictPast Q full).HasLocalDimension ⟨⟨t, ht⟩, x⟩ 4) :
    let G := closedLimitInteriorPast Q full hb
    let outer := varyingFamily (fun n => closedTangentSourcePair G z (scale (T.seq n))) T.limit
    let q n := scale (T.seq n)
    letI : ∀ n, NeZero (q n) := fun _ => inferInstanceAs (NeZero (scale _))
    ∃ S : SelectedInteriorTangentSlices Q full hb z T.limit q,
      S.time ∈ Ioo (-2 : ℝ) (-1) ∧
      ∃ O : RetainedSliceProbabilityRows outer T.comparison S.time,
        S.subseq = O.row ∧ HEq S.correspondence (T.comparison.reindex (Option.map O.row)) ∧
          ∀ k, Nonempty (RetainedSliceProbabilityRows (P k).poleRows (P k).comparison S.time) := by
  obtain ⟨S, band, _, O, same, shared, rows⟩ :=
    T.exists_physical_slices_avoiding_prescribed_null_sets scale P (fun _ => ∅)
      (fun _ => measure_empty) diverges regular
  exact ⟨S, band, O, same, shared, rows⟩

end RicciFlow.VolumeDichotomy
