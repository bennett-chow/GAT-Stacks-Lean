import RicciFlow.CheegerNaber2015.RegularConvergence.FiniteCover.Comparisons
import RicciFlow.CheegerNaber2015.RicciLimits.RegularPoints
import RicciFlow.CheegerNaber2015.CodimensionTwo.SplitLimit.RadiusCollapse

/-! # Simultaneously lifting finitely many distinct genuine singular limit points -/
noncomputable section
open Set Metric Filter
open scoped Topology ENNReal
namespace Metric.ExpandingPointedComparisons

variable {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}
    {Y : Type*} [MetricSpace Y] {p : Y} (C : ExpandingPointedComparisons o p)

theorem tendsto_dist_of_lifts {q b : ∀ i, X i} {y z : Y} {B D : ℝ}
    (hq : ∀ᶠ i in atTop, dist (q i) (o i) ≤ B) (hb : ∀ᶠ i in atTop, dist (b i) (o i) ≤ D)
    (hy : ∀ᶠ i in atTop, dist (C.map i (q i)) y ≤ C.error i)
    (hz : ∀ᶠ i in atTop, dist (C.map i (b i)) z ≤ C.error i) :
    Tendsto (fun i => dist (q i) (b i)) atTop (𝓝 (dist y z)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (by
    simpa only [mul_zero] using C.error_zero.const_mul 3)
  filter_upwards [hq, hb, hy, hz, C.radius_top.eventually_gt_atTop B,
    C.radius_top.eventually_gt_atTop D] with i hi hj hiy hjz hB hD
  have H := abs_le.mp (C.distortion i (q i) (mem_ball.mpr (hi.trans_lt hB))
    (b i) (mem_ball.mpr (hj.trans_lt hD)))
  have h := dist_dist_dist_le (C.map i (q i)) (C.map i (b i)) y z
  rw [Real.dist_eq] at h ⊢
  have hh := abs_le.mp h
  exact abs_le.mpr ⟨by linarith, by linarith⟩

include C in
theorem exists_lifts_with_convergent_distances {J : Type*} (z : J → Y) :
    ∃ q : J → ∀ i, X i,
      (∀ j, TendstoPointedGromovHausdorff X (q j) (z j)) ∧
      (∀ j, Tendsto (fun i => dist (q j i) (o i)) atTop (𝓝 (dist (z j) p))) ∧
      ∀ j k, Tendsto (fun i => dist (q j i) (q k i)) atTop (𝓝 (dist (z j) (z k))) := by
  choose q hq hy hlim using fun j => C.exists_recentered_lifts (z j)
  refine ⟨q, hlim, fun j => C.tendsto_dist_of_lifts (hq j) (B := dist (z j) p + 2) (D := 0)
    (Eventually.of_forall fun i => (dist_self (o i)).le) (hy j) ?_, ?_⟩
  · exact Eventually.of_forall fun i => by rw [C.base, dist_self]; exact (C.error_pos i).le
  · intro j k
    exact C.tendsto_dist_of_lifts (hq j) (hq k) (hy j) (hy k)

end Metric.ExpandingPointedComparisons
namespace Metric

theorem exists_separation_radius_of_finite_injection {J Y : Type*} [Finite J] [MetricSpace Y]
    (z : J → Y) (hz : Function.Injective z) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ a b, a ≠ b → 2 * r < dist (z a) (z b) := by
  let r (i : ℕ) := 1 / ((i : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto (fun i => 2 * r i) atTop (𝓝 0) := by simpa using hr.const_mul 2
  have h (a b : J) : ∀ᶠ i in atTop, a ≠ b → 2 * r i < dist (z a) (z b) := by
    by_cases hab : a = b
    · exact Eventually.of_forall fun _ h => False.elim (h hab)
    · exact (ht.eventually_lt_const (dist_pos.mpr (hz.ne hab))).mono fun _ hi _ => hi
  obtain ⟨i, hi⟩ := (eventually_all.mpr fun a => eventually_all.mpr (h a)).exists
  refine ⟨r i, by dsimp [r]; positivity, ?_, hi⟩
  apply (div_le_iff₀ (by positivity : 0 < (i : ℝ) + 1)).mpr
  linarith [Nat.cast_nonneg (α := ℝ) i]

end Metric
