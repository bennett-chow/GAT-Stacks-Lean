import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.Pointed
import DifferentialGeometry.Topology.MetricSpace.SeparatedCover
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Pulling a finite limit-ball cover back through pointed metric approximations. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
namespace Metric
universe u v

/-- In a pointed limit a finite δ-cover of the closed 2R-ball lifts to
a 3δ-cover of the R-ball in the approximating spaces. The lifted centers
are chosen in the original spaces. -/
theorem TendstoPointedGromovHausdorff.eventually_source_ball_cover
    {X : ℕ → Type u} [∀ i, PseudoMetricSpace (X i)] {p : ∀ i, X i}
    {Y : Type v} [PseudoMetricSpace Y] {b : Y} (h : TendstoPointedGromovHausdorff X p b)
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hδR : δ ≤ R)
    {S : Finset Y} (hsub : ∀ z ∈ S, z ∈ closedBall b (2 * R))
    (hcov : ∀ z ∈ closedBall b (2 * R), ∃ s ∈ S, dist z s ≤ δ) :
    ∀ᶠ i in atTop, ∃ q : S → X i, ball (p i) R ⊆ ⋃ s, ball (q s) (3 * δ) := by
  classical
  let ε := δ / 4
  have hε : 0 < ε := by dsimp [ε]; positivity
  filter_upwards [h (4 * R) (by positivity) ε hε] with i hi
  obtain ⟨f, hbase, hd, hden⟩ := hi
  have ht (s : S) : (s : Y) ∈ ball b (4 * R - ε) := by
    have hsr := hsub s s.property
    change dist (s : Y) b ≤ 2 * R at hsr
    change dist (s : Y) b < _; dsimp [ε]; linarith
  choose a ha using fun s : S => hden s (ht s)
  refine ⟨fun s => (a s).val, ?_⟩
  intro z hz
  have hzR : dist z (p i) < R := hz
  let z' : ball (p i) (4 * R) := ⟨z, show dist z (p i) < 4 * R by linarith⟩
  let p' : ball (p i) (4 * R) := ⟨p i, mem_ball_self (by positivity)⟩
  have hfb : f p' = b := hbase
  have hdist := (abs_le.mp (hd z' p')).2
  rw [hfb] at hdist
  change dist (f z') b - dist z (p i) ≤ ε at hdist
  obtain ⟨s, hs, hfs⟩ := hcov (f z') (show dist (f z') b ≤ 2 * R by dsimp [ε] at *; linarith)
  let t : S := ⟨s, hs⟩
  apply mem_iUnion.mpr
  refine ⟨t, ?_⟩
  have had := (abs_le.mp (hd z' (a t))).1
  change -ε ≤ dist (f z') (f (a t)) - dist z (a t).val at had
  have htri := dist_triangle (f z') s (f (a t))
  rw [dist_comm s (f (a t))] at htri
  have hat : dist (f (a t)) s ≤ ε := ha t
  change dist z (a t).val < 3 * δ
  dsimp [ε] at *; linarith

/-- Lower source ball volume and upper source cap volumes quantitatively
bound below the cardinality of every such finite cover in the limit. -/
theorem TendstoPointedGromovHausdorff.lower_bound_of_finite_ball_cover
    {X : ℕ → Type u} [∀ i, PseudoMetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    {p : ∀ i, X i} {Y : Type v} [PseudoMetricSpace Y] {b : Y}
    (h : TendstoPointedGromovHausdorff X p b) (μ : ∀ i, Measure (X i))
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hδR : δ ≤ R)
    {S : Finset Y} (hsub : ∀ z ∈ S, z ∈ closedBall b (2 * R))
    (hcov : ∀ z ∈ closedBall b (2 * R), ∃ s ∈ S, dist z s ≤ δ)
    {V v : ℝ≥0∞} (hV : ∀ᶠ i in atTop, V ≤ μ i (ball (p i) R))
    (hv : ∀ᶠ i in atTop, ∀ z, μ i (ball z (3 * δ)) ≤ v) : V ≤ S.card * v := by
  obtain ⟨i, ⟨q, hq⟩, hlow, hupp⟩ :=
    ((h.eventually_source_ball_cover hR hδ hδR hsub hcov).and (hV.and hv)).exists
  calc
    V ≤ μ i (ball (p i) R) := hlow
    _ ≤ μ i (⋃ s, ball (q s) (3 * δ)) := measure_mono hq
    _ ≤ ∑' s, μ i (ball (q s) (3 * δ)) := measure_iUnion_le _
    _ ≤ ∑' _ : S, v := ENNReal.tsum_le_tsum fun s => hupp (q s)
    _ = _ := by simp

end Metric
