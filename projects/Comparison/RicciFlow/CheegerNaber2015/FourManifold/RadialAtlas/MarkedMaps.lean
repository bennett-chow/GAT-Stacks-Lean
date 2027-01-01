import RicciFlow.CheegerNaber2015.RegularConvergence.FiniteCover.Comparisons
import RicciFlow.CheegerNaber2015.CodimensionTwo.HarmonicRecovery.AdditiveCompactness

/-! Simultaneous realization of source chart distances and distances to the marked center. -/
noncomputable section
open Filter Set
open scoped Topology ENNReal NNReal
namespace Metric.ExpandingPointedComparisons
variable {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] {p : ∀ i, X i}
  {Y : Type*} [MetricSpace Y] {b : Y} (C : ExpandingPointedComparisons p b)

/-- The source distance between two bounded lifts tends to the distance of their specified
limits under the same expanding comparison maps. -/
theorem tendsto_dist_of_convergent_lifts {u v : ∀ i, X i} {A B : ℝ}
    (hu : ∀ᶠ i in atTop, dist (u i) (p i) ≤ A) (hv : ∀ᶠ i in atTop, dist (v i) (p i) ≤ B)
    {y z : Y} (hy : Tendsto (fun i => C.map i (u i)) atTop (𝓝 y))
    (hz : Tendsto (fun i => C.map i (v i)) atTop (𝓝 z)) :
    Tendsto (fun i => dist (u i) (v i)) atTop (𝓝 (dist y z)) := by
  apply (hy.dist hz).congr_dist
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ C.error_zero
  filter_upwards [hu,hv,C.radius_top.eventually_gt_atTop A,C.radius_top.eventually_gt_atTop B]
    with i h₁ h₂ h₃ h₄
  rw [Real.dist_eq]
  exact C.distortion i _ (h₁.trans_lt h₃) _ (h₂.trans_lt h₄)

/-- A compact family of uniformly Lipschitz source maps in a bounded region has a uniform
subsequential limit in the prescribed marked comparisons. The maps may be discontinuous
after applying those comparisons. -/
theorem exists_uniform_limit_of_source_maps [ProperSpace Y] {K : Type*} [MetricSpace K]
    [CompactSpace K] (f : ∀ i, K → X i) {L : ℝ≥0} (hl : ∀ i, LipschitzWith L (f i))
    {B : ℝ} (hb : ∀ᶠ i in atTop, ∀ z, dist (f i z) (p i) ≤ B) :
    ∃ (σ : ℕ → ℕ) (F : K → Y), StrictMono σ ∧ LipschitzWith L F ∧
      TendstoUniformly (fun i z => C.map (σ i) (f (σ i) z)) F atTop := by
  obtain ⟨τ,hτ,hτall⟩ := extraction_forall_of_eventually (fun _ : ℕ =>
    hb.and ((C.radius_top.eventually_gt_atTop B).and
      (C.error_zero.eventually_lt_const zero_lt_one)))
  let v i z := C.map (τ i) (f (τ i) z)
  have hin i z : f (τ i) z ∈ ball (p (τ i)) (C.radius (τ i)) :=
    ((hτall i).1 z).trans_lt (hτall i).2.1
  have hB i z : dist (v i z) b ≤ B+1 := by
    have hd := (abs_le.mp (C.distortion _ _ (hin i z) _ (mem_ball_self (C.radius_pos _)))).2
    rw [C.base] at hd
    dsimp only [v]
    linarith [(hτall i).1 z, (hτall i).2.2]
  have hLip i z w : dist (v i z) (v i w) ≤ L * dist z w + C.error (τ i) := by
    have hd := (abs_le.mp (C.distortion _ _ (hin i z) _ (hin i w))).2
    dsimp only [v]
    linarith [(hl (τ i)).dist_le_mul z w]
  obtain ⟨σ,F,hσ,hF,hconv⟩ := exists_tendstoUniformly_subseq_of_additive_lipschitz v b hB
    (C.error_zero.comp hτ.tendsto_atTop) hLip
  exact ⟨τ ∘ σ,F,hτ.comp hσ,hF,hconv⟩

/-- Uniformly convergent source parameter maps retain a full neighborhood of the recentered
limit whenever their source images contain a common-radius neighborhood of each source center. -/
theorem ball_subset_range_of_uniform_limit {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f : ∀ i, K → X i) {F : K → Y} (hF : Continuous F)
    (hconv : TendstoUniformly (fun i z => C.map i (f i z)) F atTop)
    {c : ∀ i, X i} {B : ℝ} (hb : ∀ᶠ i in atTop, dist (c i) (p i) ≤ B) {y : Y}
    (hc : Tendsto (fun i => C.map i (c i)) atTop (𝓝 y))
    {ρ : ℝ} (hcov : ∀ i, ball (c i) ρ ⊆ range (f i)) : ball y ρ ⊆ range F := by
  intro z hz
  obtain ⟨a,ha,haz,_⟩ := C.exists_recentered_lifts z
  have hlim : Tendsto (fun i => C.map i (a i)) atTop (𝓝 z) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [haz,C.error_zero.eventually_lt_const hε] with i hi hj
    exact hi.trans_lt hj
  have hdist := C.tendsto_dist_of_convergent_lifts ha hb hlim hc
  have hnear := hdist.eventually_lt_const (show dist z y < ρ from hz)
  rw [← (isCompact_range hF).isClosed.closure_eq, mem_closure_iff]
  intro ε hε
  obtain ⟨i,hi,hu,hs⟩ := (hnear.and ((Metric.tendstoUniformly_iff.mp hconv (ε/2)
    (half_pos hε)).and (Metric.tendsto_nhds.mp hlim (ε/2) (half_pos hε)))).exists
  obtain ⟨w,hw⟩ := hcov i hi
  refine ⟨F w,mem_range_self w,?_⟩
  have hh := hu w
  rw [hw] at hh
  linarith [dist_triangle z (C.map i (a i)) (F w),dist_comm z (C.map i (a i)),
    dist_comm (F w) (C.map i (a i))]

end Metric.ExpandingPointedComparisons
