import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedApproximation
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Topology.MetricSpace.PointedRecenter

/-! Prescribed pointed comparison maps on expanding observation balls. -/
noncomputable section
open Set Filter
open scoped Topology
namespace Metric
variable {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)]
    {Y : Type*} [PseudoMetricSpace Y] {o : ∀ i, X i} {b : Y}

/-- Comparison data on growing balls with one fixed sequence of globally evaluable maps.
All assertions about the values of those maps use points in the observation balls. -/
structure ExpandingPointedComparisons (o : ∀ i, X i) (b : Y) where
  map : ∀ i, X i → Y
  radius : ℕ → ℝ
  error : ℕ → ℝ
  radius_pos : ∀ i, 0 < radius i
  radius_top : Tendsto radius atTop atTop
  error_pos : ∀ i, 0 < error i
  error_zero : Tendsto error atTop (𝓝 0)
  base : ∀ i, map i (o i) = b
  distortion : ∀ i x, x ∈ ball (o i) (radius i) → ∀ y ∈ ball (o i) (radius i),
    |dist (map i x) (map i y) - dist x y| ≤ error i
  dense : ∀ i y, y ∈ ball b (radius i - error i) →
    ∃ x ∈ ball (o i) (radius i), dist (map i x) y ≤ error i

namespace ExpandingPointedComparisons
variable (C : ExpandingPointedComparisons o b)

/-- Restrict the same comparison maps to a subsequence without recalibrating them. -/
def reindex (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    ExpandingPointedComparisons (fun i => o (σ i)) b where
  map i := C.map (σ i)
  radius := C.radius ∘ σ
  error := C.error ∘ σ
  radius_pos i := C.radius_pos (σ i)
  radius_top := C.radius_top.comp hσ.tendsto_atTop
  error_pos i := C.error_pos (σ i)
  error_zero := C.error_zero.comp hσ.tendsto_atTop
  base i := C.base (σ i)
  distortion i := C.distortion (σ i)
  dense i := C.dense (σ i)

include C in
theorem toPointed : TendstoPointedGromovHausdorff X o b := by
  exact tendstoPointedGromovHausdorff_of_expanding_approximations X o b C.radius C.error
    C.radius_pos C.radius_top C.error_zero (fun i x => C.map i x.val) C.base
    (fun i x y => C.distortion i x x.property y y.property)
    (fun i y hy => by
      obtain ⟨x, hx, hd⟩ := C.dense i y hy
      exact ⟨⟨x, hx⟩, hd⟩)

/-- Every prescribed limit point has bounded lifts for these same comparison maps.
The entire sequence, recentered at the chosen lifts, converges to the new marked point. -/
theorem exists_recentered_lifts (y : Y) :
    ∃ q : ∀ i, X i, (∀ᶠ i in atTop, dist (q i) (o i) ≤ dist y b + 2) ∧
      (∀ᶠ i in atTop, dist (C.map i (q i)) y ≤ C.error i) ∧
      TendstoPointedGromovHausdorff X q y := by
  classical
  let P (i : ℕ) := ∃ x ∈ ball (o i) (C.radius i), dist (C.map i x) y ≤ C.error i
  let q (i : ℕ) := if h : P i then h.choose else o i
  have hP : ∀ᶠ i in atTop, P i := by
    filter_upwards [C.radius_top.eventually_gt_atTop (dist y b + 2),
      C.error_zero.eventually_lt_const zero_lt_one] with i hi hε
    apply C.dense
    change dist y b < _
    linarith
  have hq : ∀ᶠ i in atTop, q i ∈ ball (o i) (C.radius i) ∧
      dist (C.map i (q i)) y ≤ C.error i := hP.mono fun i hi => by
    exact (show q i = hi.choose from dite_eq_left hi) ▸ hi.choose_spec
  refine ⟨q, ?_, hq.mono (fun _ hi => hi.2), ?_⟩
  · filter_upwards [hq, C.error_zero.eventually_lt_const zero_lt_one] with i hi hε
    have hd := (abs_le.mp (C.distortion i (q i) hi.1 (o i) (mem_ball_self (C.radius_pos i)))).1
    rw [C.base] at hd
    linarith [dist_triangle (C.map i (q i)) y b, hi.2]
  · intro R hR ε hε
    filter_upwards [hq, C.radius_top.eventually_gt_atTop (R + dist y b + 5),
      C.error_zero.eventually_lt_const zero_lt_one,
      C.error_zero.eventually_lt_const (show 0 < ε / 4 by positivity)] with i hi hL hδ hδε
    let F (x : ball (o i) (C.radius i)) := C.map i x.val
    have hden (z : Y) (hz : z ∈ ball b (C.radius i - C.error i)) :
        ∃ x, dist (F x) z ≤ C.error i := by
      obtain ⟨x, hx, hd⟩ := C.dense i z hz
      exact ⟨⟨x, hx⟩, hd⟩
    obtain ⟨_, f, hf0, hfd, hfden⟩ := exists_pointed_approximation_recenter
      (o i) b y (C.radius i) R (C.error i) (C.radius_pos i) hR (C.error_pos i) (by linarith) F
      (C.base i) (fun x z => C.distortion i x x.property z z.property) hden ⟨q i, hi.1⟩ hi.2
    refine ⟨f, hf0, fun x z => (hfd x z).trans (by linarith), fun z hz => ?_⟩
    obtain ⟨x, hx⟩ := hfden z (ball_subset_ball (by linarith) hz)
    exact ⟨x, hx.trans (by linarith)⟩

end ExpandingPointedComparisons

/-- Ordinary pointed convergence provides such comparisons with the standard radii
i+1 and errors 1/(i+1) on a single strict subsequence. -/
theorem TendstoPointedGromovHausdorff.exists_expandingPointedComparisons
    (h : TendstoPointedGromovHausdorff X o b) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ Nonempty (ExpandingPointedComparisons (fun i => o (σ i)) b) := by
  classical
  let R (i : ℕ) := (i : ℝ) + 1
  let η (i : ℕ) := 1 / R i
  have hR (i) : 0 < R i := by dsimp [R]; positivity
  have hη (i) : 0 < η i := by dsimp [η]; exact one_div_pos.mpr (hR _)
  obtain ⟨σ, hσ, hh⟩ := extraction_forall_of_eventually (fun i => h (R i) (hR i) (η i) (hη i))
  choose f hf0 hfd hden using hh
  let F (i) (x : X (σ i)) := if hx : x ∈ ball (o (σ i)) (R i) then f i ⟨x, hx⟩ else b
  have he (i) (x : X (σ i)) (hx : x ∈ ball (o (σ i)) (R i)) : F i x = f i ⟨x, hx⟩ :=
    dite_eq_left hx
  refine ⟨σ, hσ, ⟨⟨F, R, η, hR, tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds,
    hη, tendsto_one_div_add_atTop_nhds_zero_nat, fun i => ?_, ?_, ?_⟩⟩⟩
  · rw [he _ _ (mem_ball_self (hR i)), hf0 i]
  · intro i x hx y hy
    rw [he i x hx, he i y hy]
    exact hfd i ⟨x, hx⟩ ⟨y, hy⟩
  · intro i y hy
    obtain ⟨x, hx⟩ := hden i y hy
    exact ⟨x, x.property, (he i x x.property) ▸ hx⟩

end Metric
