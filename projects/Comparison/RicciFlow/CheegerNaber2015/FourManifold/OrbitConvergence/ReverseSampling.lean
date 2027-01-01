import RicciFlow.CheegerNaber2015.CodimensionTwo.SharpVolumeTransfer.MeasurableApproximation

/-! Measurable lifts of a fixed limit ball into the original spaces. -/
noncomputable section
open Set Metric Filter TopologicalSpace MeasureTheory
open scoped Topology
namespace Metric

/-- A single measurable selection lifts the limit two-ball. Radial errors and inverse
images of every source ball are controlled on the same selection. -/
theorem TendstoPointedGromovHausdorff.eventually_lift_limit_twoBall
    {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] [∀ i, MeasurableSpace (X i)] {p : ∀ i, X i}
    {Y : Type*} [PseudoMetricSpace Y] [SeparableSpace Y] [MeasurableSpace Y] [BorelSpace Y] {b : Y}
    (h : TendstoPointedGromovHausdorff X p b) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) :
    ∀ᶠ i in atTop, ∃ f : Y → X i, Measurable f ∧
      (∀ y ∈ ball b 2, |dist (f y) (p i) - dist y b| ≤ 3 * δ) ∧
      ∀ z ∈ ball (p i) 1, ∃ w : Y, ∀ s : ℝ, f ⁻¹' ball z s ∩ ball b 2 ⊆ ball w (s + 3 * δ) := by
  classical
  let : Nonempty Y := ⟨b⟩
  let D := denseSeq Y
  have hnear (y : Y) : ∃ k, dist y (D k) < δ :=
    Metric.denseRange_iff.mp (denseRange_denseSeq _) y δ hδ
  let j (y : Y) := Nat.find (hnear y)
  have hj : Measurable j := measurable_find hnear fun k => (isOpen_lt
    (continuous_id.dist continuous_const) continuous_const).measurableSet
  have hj' (y : Y) : dist y (D (j y)) < δ := Nat.find_spec (hnear y)
  filter_upwards [h 5 (by norm_num) δ hδ] with i ⟨F,hp,hd,hden⟩
  let p' : ball (p i) 5 := ⟨p i,mem_ball_self (by norm_num)⟩
  let u (k : ℕ) : ball (p i) 5 :=
    if hk : D k ∈ ball b (5-δ) then (hden (D k) hk).choose else p'
  let f (y : Y) := (u (j y)).val
  have hFy (y : Y) (hy : y ∈ ball b 2) : dist y (F (u (j y))) ≤ 2 * δ := by
    have hr : dist y b < 2 := hy
    have hk : D (j y) ∈ ball b (5-δ) := mem_ball.mpr (by
      linarith [dist_triangle (D (j y)) y b,dist_comm (D (j y)) y,hj' y])
    have hsel : dist (F (u (j y))) (D (j y)) ≤ δ := by
      dsimp only [u]; rw [dite_eq_left hk]; exact (hden (D (j y)) hk).choose_spec
    linarith [dist_triangle y (D (j y)) (F (u (j y))),dist_comm (D (j y)) (F (u (j y))),hj' y]
  refine ⟨f,(measurable_of_countable (fun k => (u k).val)).comp hj,?_,?_⟩
  · intro y hy
    have hdist := abs_le.mp (hd (u (j y)) p')
    rw [show F p' = b from hp] at hdist
    change -δ ≤ dist (F (u (j y))) b - dist (f y) (p i) ∧
      dist (F (u (j y))) b - dist (f y) (p i) ≤ δ at hdist
    apply abs_le.mpr
    have ht := hFy y hy
    constructor <;> linarith [dist_triangle y (F (u (j y))) b,dist_triangle (F (u (j y))) y b,
      dist_comm y (F (u (j y)))]
  · intro z hz
    let z' : ball (p i) 5 := ⟨z,ball_subset_ball (by norm_num) hz⟩
    refine ⟨F z',?_⟩
    rintro s y ⟨hy,hy'⟩
    have hdist := (abs_le.mp (hd (u (j y)) z')).2
    change dist (F (u (j y))) (F z') - dist (f y) z ≤ δ at hdist
    change dist (f y) z < s at hy
    exact mem_ball.mpr (by linarith [hFy y hy',dist_triangle y (F (u (j y))) (F z')])

end Metric
