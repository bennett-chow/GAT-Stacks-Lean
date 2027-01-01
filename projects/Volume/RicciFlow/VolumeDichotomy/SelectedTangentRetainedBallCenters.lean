/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.InteriorTangentSlices
import RicciFlow.Bamler.MetricFlow.PairTimewiseProbability
import RicciFlow.Bamler.MetricFlow.PointRepresentationStrict
import RicciFlow.Bamler.MetricFlow.ChangeOfBasepointCompact

/-! # Source centers with positive heat mass at the selected tangent time -/
noncomputable section
open Set Filter Metric MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.SelectedInteriorTangentSlices
variable {h b : ℝ} {Q : MetricFlowPair.{u} (Iic h)} {full : Q.times = Iic h} {hb : b < h}
  {z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩}
  {T : MetricFlowPair.{u} (Iic (0 : ℝ))} {scale : ℕ → ℝ≥0} [∀ n, NeZero (scale n)]
  (S : SelectedInteriorTangentSlices Q full hb z T scale)

/-- For any prescribed strict representatives of the target point, the original
conjugate probabilities put uniformly positive mass on their radius-three balls. -/
theorem positive_retained_ball_mass_of_converging_centers
    (hint : ∀ t, (closedLimitStrictPast Q full).IsIntrinsicAt t)
    (p : T.flow.Slice ⟨S.time, S.mem_times none⟩) (κ : ℕ → ℕ) (mono : StrictMono κ)
    (ht : ∀ o : Option ℕ, S.time ∈ S.correspondence.times (o.map κ))
    (point : ∀ n, (S.normalized hint (κ n)).model.M)
    (approach : Tendsto (fun n => S.correspondence.embedding (some (κ n)) ⟨S.time,ht (some n)⟩
      ((S.normalized hint (κ n)).identify (point n))) atTop
        (𝓝 (S.correspondence.embedding none ⟨S.time,ht none⟩ p))) :
    ∃ β > (0 : ℝ), ∀ᶠ n in atTop, β ≤
      ((S.family (some (κ n))).conjugate.probability
        ⟨S.time, S.mem_times (some (κ n))⟩).toMeasure.real
          (ball ((S.normalized hint (κ n)).identify (point n)) 3) := by
  let C := S.correspondence.reindex (Option.map κ)
  let μ (o : Option ℕ) := (S.family (o.map κ)).conjugate.probability
    ⟨S.time,C.subset_domain o (ht o)⟩
  have conv := (S.convergence.comp_strictMono mono).strictlyConvergesWithin_probability ht
    (mem_singleton S.time)
  let y : ∀ o : Option ℕ, (S.family (o.map κ)).flow.Slice ⟨S.time,C.subset_domain o (ht o)⟩
    | none => p
    | some n => (S.normalized hint (κ n)).identify (point n)
  let mass := (μ none).toMeasure (ball p 1)
  have pos : 0 < mass := (Measure.mem_support_iff_forall p).mp
    ((T.fullSupport _).symm ▸ mem_univ p) _ (ball_mem_nhds p zero_lt_one)
  obtain ⟨a,ha,below⟩ := exists_between pos
  have af : a ≠ ⊤ := (below.trans_le le_top).ne
  have lower := C.eventually_lt_measure_ball_of_strictlyConvergesWithin ht μ conv y approach
    (by norm_num : (1 : ℝ) < 3) below
  refine ⟨a.toReal,ENNReal.toReal_pos ha.ne' af,?_⟩
  filter_upwards [lower] with n hn
  exact ENNReal.toReal_mono (measure_ne_top _ _) hn.le

/-- At the retained comparison time, choose actual source centers approaching
the prescribed target point in the ambient correspondence. Their native
distinguished probabilities give uniformly positive mass to the radius-three
balls. The same centers work on every further subsequence. -/
theorem exists_centers_with_positive_retained_ball_mass
    (hint : ∀ t, (closedLimitStrictPast Q full).IsIntrinsicAt t)
    (p : T.flow.Slice ⟨S.time, S.mem_times none⟩) :
    ∃ (κ : ℕ → ℕ) (_ : StrictMono κ)
      (ht : ∀ o : Option ℕ, S.time ∈ S.correspondence.times (o.map κ))
      (point : ∀ n, (S.normalized hint (κ n)).model.M),
      Tendsto (fun n => S.correspondence.embedding (some (κ n)) ⟨S.time,ht (some n)⟩
        ((S.normalized hint (κ n)).identify (point n))) atTop
          (𝓝 (S.correspondence.embedding none ⟨S.time,ht none⟩ p)) ∧
      ∃ β > (0 : ℝ), ∀ᶠ n in atTop, β ≤
        ((S.family (some (κ n))).conjugate.probability
          ⟨S.time, S.mem_times (some (κ n))⟩).toMeasure.real
            (ball ((S.normalized hint (κ n)).identify (point n)) 3) := by
  have window : Icc S.time S.time ⊆ Iic (0 : ℝ) := by
    intro r hr
    exact hr.2.trans S.negative.le
  obtain ⟨m,hm⟩ := eventually_atTop.mp (S.convergence S.time S.time window).2.1
  let κ (n : ℕ) := n+m
  have mono : StrictMono κ := fun _ _ lt => Nat.add_lt_add_right lt m
  let C := S.correspondence.reindex (Option.map κ)
  have ht : ∀ o, S.time ∈ C.times o := by
    rintro (_ | n)
    · exact ((hm m le_rfl).2 ⟨mem_singleton S.time,le_rfl,le_rfl⟩).2
    · exact ((hm (κ n) (Nat.le_add_left m n)).2 ⟨mem_singleton S.time,le_rfl,le_rfl⟩).1
  let μ (o : Option ℕ) := (S.family (o.map κ)).conjugate.probability
    ⟨S.time,C.subset_domain o (ht o)⟩
  have conv := (S.convergence.comp_strictMono mono).strictlyConvergesWithin_probability ht
    (mem_singleton S.time)
  obtain ⟨xs,approach⟩ := C.exists_tendsto_embedding_of_strictlyConvergesWithin ht μ conv
    (T.fullSupport _) p
  let point n := (S.normalized hint (κ n)).identify.symm (xs n)
  have hit n : (S.normalized hint (κ n)).identify (point n) = xs n :=
    (S.normalized hint (κ n)).identify.apply_symm_apply _
  have tend : Tendsto (fun n => S.correspondence.embedding (some (κ n)) ⟨S.time,ht (some n)⟩
      ((S.normalized hint (κ n)).identify (point n))) atTop
        (𝓝 (S.correspondence.embedding none ⟨S.time,ht none⟩ p)) := by
    simp only [hit]
    exact approach
  exact ⟨κ,mono,ht,point,tend,
    S.positive_retained_ball_mass_of_converging_centers hint p κ mono ht point tend⟩

end RicciFlow.VolumeDichotomy.SelectedInteriorTangentSlices
